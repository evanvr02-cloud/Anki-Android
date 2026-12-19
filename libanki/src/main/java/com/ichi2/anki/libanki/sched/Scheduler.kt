// SPDX-License-Identifier: GPL-3.0-or-later
// SPDX-FileCopyrightText: Copyright (c) 2022 Ankitects Pty Ltd <https://apps.ankiweb.net>

package com.ichi2.anki.libanki.sched

import androidx.annotation.CheckResult
import androidx.annotation.VisibleForTesting
import androidx.annotation.WorkerThread
import anki.collection.OpChanges
import anki.collection.OpChangesWithCount
import anki.config.ConfigKey
import anki.config.OptionalStringConfigKey
import anki.config.optionalStringConfigKey
import anki.decks.DeckTreeNode
import anki.decks.FilteredDeckForUpdate
import anki.frontend.SchedulingStatesWithContext
import anki.i18n.FormatTimespanRequest
import anki.scheduler.BuryOrSuspendCardsRequest
import anki.scheduler.CardAnswer
import anki.scheduler.CardAnswer.Rating
import anki.scheduler.CongratsInfoResponse
import anki.scheduler.CustomStudyDefaultsResponse
import anki.scheduler.CustomStudyRequest
import anki.scheduler.QueuedCards
import anki.scheduler.RepositionDefaultsResponse
import anki.scheduler.SchedTimingTodayResponse
import anki.scheduler.SchedulingContext
import anki.scheduler.SchedulingState
import anki.scheduler.SchedulingStates
import anki.scheduler.UnburyDeckRequest
import anki.scheduler.cardAnswer
import anki.scheduler.scheduleCardsAsNewRequest
import com.ichi2.anki.common.time.SECONDS_PER_DAY
import com.ichi2.anki.common.time.TimeManager.time
import com.ichi2.anki.libanki.Card
import com.ichi2.anki.libanki.CardId
import com.ichi2.anki.libanki.CardType
import com.ichi2.anki.libanki.Collection
import com.ichi2.anki.libanki.DeckConfig
import com.ichi2.anki.libanki.DeckId
import com.ichi2.anki.libanki.EpochSeconds
import com.ichi2.anki.libanki.NoteId
import com.ichi2.anki.libanki.QueueType
import com.ichi2.anki.libanki.Utils
import com.ichi2.anki.libanki.utils.LibAnkiAlias
import com.ichi2.anki.libanki.utils.NotInPyLib
import net.ankiweb.rsdroid.RustCleanup
import org.json.JSONObject
import org.slf4j.LoggerFactory
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.max
import kotlin.math.pow
import kotlin.math.roundToLong

private val logger = LoggerFactory.getLogger(Scheduler::class.java)

/** Maximum number of revlog rows read per kind of rep when estimating the ETA. */
private const val ETA_MAX_REPS = 400

/** Revlog entries older than this many days are ignored, however few newer ones there are. */
private const val ETA_MAX_AGE_DAYS = 60

/** The weight of a rep halves every this many reps back in time. */
private const val ETA_HALF_LIFE_REPS = 150.0

/** Fraction of the fastest, and of the slowest, reps that is dropped before averaging the time. */
private const val ETA_TRIM_FRACTION = 0.05

/** Below this many reps nothing is trimmed. */
private const val ETA_MIN_REPS_TO_TRIM = 20

/** How many reps of evidence the whole-collection average is worth when blending it with a deck's own average. */
private const val ETA_PRIOR_STRENGTH = 30.0

/** Used when the revlog has nothing for a kind of rep: a 20 second rep that always succeeds. */
private const val ETA_DEFAULT_TIME_MS = 20000.0
private const val ETA_DEFAULT_SUCCESS = 1.0

/** Used when there is no history of new cards: 1 rep to see the card, and 1 more to learn it. */
private const val ETA_DEFAULT_REPS_PER_NEW = 2.0
private const val ETA_MAX_REPS_PER_NEW = 6.0

/** Lower bound of the relearn success rate, so that the expected number of repeated reps stays finite. */
private const val ETA_MIN_RELEARN_SUCCESS = 0.05

/** Two reps further apart than this belong to different sessions. */
private const val ETA_SESSION_GAP_MS = 5 * 60 * 1000L
private const val ETA_MIN_SESSION_REPS = 5
private const val ETA_OVERHEAD_MAX_REPS = 1500
private const val ETA_MAX_OVERHEAD = 2.0

private const val ETA_MAX_FSRS_CARDS = 5000
private const val ETA_MIN_FSRS_CARDS = 20

/** One row of the revlog. */
private data class EtaRep(
    val timeMs: Double,
    val success: Boolean,
    val cardId: Long,
)

/** Summary of a list of [EtaRep]. */
private data class EtaRepStats(
    val timeMs: Double,
    val successRate: Double,
    val reps: Int,
    val cards: Int,
)

/** The rates [Scheduler.eta] works with. */
private data class EtaModel(
    val scope: String,
    val newTimeMs: Double,
    val repsPerNew: Double,
    val revTimeMs: Double,
    val revSuccess: Double,
    val relrnTimeMs: Double,
    val relrnSuccess: Double,
    val overhead: Double,
    val fsrsReviewFailRate: Double?,
)

/**
 * A parameter for [Scheduler.setDueDate]
 * This contains 3 elements:
 * * start (int)
 * * end (int - optional)
 * * change interval (optional - represented as a "!" suffix)
 *
 * examples:
 * ```
 * 0 = today
 * 1! = tomorrow + change interval to 1
 * 3-7 = random choice of 3-7 days
 * ```
 */
@JvmInline
@NotInPyLib
value class SetDueDateDays(
    val value: String,
)

data class CurrentQueueState(
    val topCard: Card,
    val countsIndex: Counts.Queue,
    var states: SchedulingStates,
    val context: SchedulingContext,
    val counts: Counts,
    val timeboxReached: Collection.TimeboxReached?,
    val learnAheadSecs: Int,
    val customSchedulingJs: String,
) {
    fun schedulingStatesWithContext(): SchedulingStatesWithContext =
        anki.frontend.schedulingStatesWithContext {
            states = this@CurrentQueueState.states
            context = this@CurrentQueueState.context
        }
}

@WorkerThread
open class Scheduler(
    val col: Collection,
) {
    /** Legacy API */
    open val card: Card?
        get() =
            queuedCards.cardsList.firstOrNull()?.card?.let {
                Card(it).apply { startTimer() }
            }

    fun currentQueueState(): CurrentQueueState? {
        val queue = queuedCards
        return queue.cardsList.firstOrNull()?.let {
            CurrentQueueState(
                topCard = Card(it.card).apply { startTimer() },
                countsIndex =
                    when (it.queue) {
                        QueuedCards.Queue.NEW -> Counts.Queue.NEW
                        QueuedCards.Queue.LEARNING -> Counts.Queue.LRN
                        QueuedCards.Queue.REVIEW -> Counts.Queue.REV
                        QueuedCards.Queue.UNRECOGNIZED, null -> TODO("unrecognized queue")
                    },
                states = it.states,
                context = it.context,
                counts = Counts(queue.newCount, queue.learningCount, queue.reviewCount),
                timeboxReached = col.timeboxReached(),
                learnAheadSecs = learnAheadSeconds(),
                customSchedulingJs = col.config.get("cardStateCustomizer") ?: "",
            )
        }
    }

    /** The time labels for the four answer buttons. */
    @LibAnkiAlias("describe_next_states")
    fun describeNextStates(states: SchedulingStates): List<String> = col.backend.describeNextStates(states)

    private val queuedCards: QueuedCards
        get() = col.backend.getQueuedCards(fetchLimit = 1, intradayLearningOnly = false)

    open fun answerCard(
        info: CurrentQueueState,
        rating: Rating,
    ): OpChanges =
        col.backend.answerCard(buildAnswer(info.topCard, info.states, rating)).also {
            numberOfAnswersRecorded += 1
        }

    /** Legacy path, used by tests. */
    open fun answerCard(
        card: Card,
        rating: Rating,
    ) {
        val states = col.backend.getSchedulingStates(card.id)
        col.backend.answerCard(
            buildAnswer(card = card, states = states, rating = rating),
        )
        numberOfAnswersRecorded += 1
        // tests assume the card was mutated
        card.load(col)
    }

    /** True if new state marks the card as a leech. */
    @LibAnkiAlias("state_is_leech")
    fun stateIsLeech(state: SchedulingState): Boolean = col.backend.stateIsLeech(state)

    fun buildAnswer(
        card: Card,
        states: SchedulingStates,
        rating: Rating,
    ): CardAnswer =
        cardAnswer {
            cardId = card.id
            currentState = states.current
            newState = stateFromEase(states, rating)
            this.rating = rating
            answeredAtMillis = time.intTimeMS()
            millisecondsTaken = card.timeTaken(col)
        }

    /** Update card to provided state, and remove it from queue. */
    @LibAnkiAlias("answer_card")
    fun answerCard(input: CardAnswer): OpChanges = col.backend.answerCard(input)

    /**
     * @return Number of new, rev and lrn card to review in selected deck. Sum of elements of counts.
     */
    fun totalCount(): Int = counts().count()

    fun counts(): Counts =
        queuedCards.let {
            Counts(it.newCount, it.learningCount, it.reviewCount)
        }

    // only used by tests
    fun newCount(): Int = counts().new

    // only used by a test
    fun lrnCount(): Int = counts().lrn

    /** Only used by tests. */
    fun countIdx(): Counts.Queue =
        when (queuedCards.cardsList.first().queue) {
            QueuedCards.Queue.NEW -> Counts.Queue.NEW
            QueuedCards.Queue.LEARNING -> Counts.Queue.LRN
            QueuedCards.Queue.REVIEW -> Counts.Queue.REV
            QueuedCards.Queue.UNRECOGNIZED, null -> TODO("unrecognized queue")
        }

    /**
     * Number of [answerCard] was called since this scheduler object was created.
     * Note that when the user undo a review, this number is not decremented.
     */
    var numberOfAnswersRecorded: Int = 0

    /** Only provided for legacy unit tests. */
    fun nextIvl(
        card: Card,
        rating: Rating,
    ): Long {
        val states = col.backend.getSchedulingStates(card.id)
        val state = stateFromEase(states, rating)
        return intervalForState(state)
    }

    /**
     * Update a V1 scheduler collection to V2. Requires full sync.
     *
     * @throws com.ichi2.anki.libanki.exception.ConfirmModSchemaException
     */
    fun upgradeToV2() {
        col.modSchema(check = true)
        col.backend.upgradeScheduler()
        col._loadScheduler()
    }

    /**
     * @param cids Ids of cards to bury
     */
    fun buryCards(cids: Iterable<CardId>): OpChangesWithCount = buryCards(cids, manual = true)

    /**
     * @param cids Ids of cards to unbury
     */
    fun unburyCards(cids: Iterable<CardId>): OpChanges = col.backend.restoreBuriedAndSuspendedCards(cids)

    /**
     * @param ids Id of cards to suspend
     */
    open fun suspendCards(ids: Iterable<CardId>): OpChangesWithCount {
        val cids = ids.toList()
        logger.info("suspending {} card(s)", cids.size)
        return col.backend.buryOrSuspendCards(
            cardIds = cids,
            noteIds = listOf(),
            mode = BuryOrSuspendCardsRequest.Mode.SUSPEND,
        )
    }

    open fun suspendNotes(ids: Iterable<NoteId>): OpChangesWithCount =
        col.backend.buryOrSuspendCards(
            cardIds = listOf(),
            noteIds = ids,
            mode = BuryOrSuspendCardsRequest.Mode.SUSPEND,
        )

    /**
     * @param ids Id of cards to unsuspend
     */
    open fun unsuspendCards(ids: Iterable<CardId>): OpChanges {
        val cids = ids.toList()
        logger.info("unsuspending {} card(s)", cids.size)
        return col.backend.restoreBuriedAndSuspendedCards(
            cids = cids,
        )
    }

    /**
     * @param cids Ids of the cards to bury
     * @param manual Whether bury is made manually or not. Only useful for sched v2.
     */
    @VisibleForTesting
    open fun buryCards(
        cids: Iterable<CardId>,
        manual: Boolean,
    ): OpChangesWithCount {
        val mode =
            if (manual) {
                BuryOrSuspendCardsRequest.Mode.BURY_USER
            } else {
                BuryOrSuspendCardsRequest.Mode.BURY_SCHED
            }
        return col.backend.buryOrSuspendCards(
            cardIds = cids,
            noteIds = listOf(),
            mode = mode,
        )
    }

    /**
     * Bury all cards for note until next session.
     * @param nids The id of the targeted note.
     */
    open fun buryNotes(nids: List<NoteId>): OpChangesWithCount =
        col.backend.buryOrSuspendCards(
            cardIds = listOf(),
            noteIds = nids,
            mode = BuryOrSuspendCardsRequest.Mode.BURY_USER,
        )

    @RustCleanup("check if callers use the correct UnburyDeckRequest.Mode for their cases")
    fun unburyDeck(
        deckId: DeckId,
        mode: UnburyDeckRequest.Mode = UnburyDeckRequest.Mode.ALL,
    ): OpChanges = col.backend.unburyDeck(deckId, mode)

    /**
     * @return Whether there are buried card is selected deck
     */
    fun haveBuried(): Boolean {
        val info = congratulationsInfo()
        return info.haveUserBuried || info.haveSchedBuried
    }

    /** @return whether there are cards in learning, with review due the same
     * day, in the selected decks.
     */
    open fun hasCardsTodayAfterStudyAheadLimit(): Boolean = col.backend.congratsInfo().secsUntilNextLearn < 86_400

    /**
     * @param ids Ids of cards to put at the end of the new queue.
     */
    open fun forgetCards(
        ids: List<CardId>,
        restorePosition: Boolean = false,
        resetCounts: Boolean = false,
    ): OpChanges {
        val request =
            scheduleCardsAsNewRequest {
                cardIds.addAll(ids)
                log = true
                this.restorePosition = restorePosition
                this.resetCounts = resetCounts
            }
        return col.backend.scheduleCardsAsNew(request)
    }

    /**
     * Put cards in review queue with a new interval in days (min, max).
     *
     * @param ids The list of card ids to be affected
     * @param imin the minimum interval (inclusive)
     * @param imax The maximum interval (inclusive)
     */
    open fun reschedCards(
        ids: List<CardId>,
        imin: Int,
        imax: Int,
    ): OpChanges = col.backend.setDueDate(ids, "$imin-$imax!", OptionalStringConfigKey.getDefaultInstance())

    /**
     * Set cards to be due in [days], turning them into review cards if necessary.
     * `days` can be of the form '5' or '5..7'. See [SetDueDateDays]
     * If `config_key` is provided, provided days will be remembered in config.
     */
    fun setDueDate(
        cardIds: List<CardId>,
        days: SetDueDateDays,
        configKey: ConfigKey.String? = null,
    ): OpChanges {
        val key: OptionalStringConfigKey?
        if (configKey != null) {
            key = optionalStringConfigKey { this.key = configKey }
        } else {
            key = null
        }

        logger.info("updating due date of {} card(s) to '{}'", cardIds.size, days.value)

        return col.backend.setDueDate(
            cardIds = cardIds,
            days = days.value,
            // this value is optional; the auto-generated typing is wrong
            configKey = key ?: OptionalStringConfigKey.getDefaultInstance(),
        )
    }

    /**
     * @param cids Ids of card to set to new and sort
     * @param start The lowest due value for those cards
     * @param step The step between two successive due value set to those cards
     * @param shuffle Whether the list should be shuffled.
     * @param shift Whether the cards already new should be shifted to make room for cards of cids
     */
    open fun sortCards(
        cids: List<CardId>,
        start: Int,
        step: Int = 1,
        shuffle: Boolean = false,
        shift: Boolean = false,
    ): OpChangesWithCount =
        col.backend.sortCards(
            cardIds = cids,
            startingFrom = start,
            stepSize = step,
            randomize = shuffle,
            shiftExisting = shift,
        )

    /**
     * Randomize the cards of did
     * @param did Id of a deck
     */
    open fun randomizeCards(did: DeckId) {
        col.backend.sortDeck(deckId = did, randomize = true)
    }

    /**
     * Sort the cards of deck `id` by creation date of the note
     * @param did Id of a deck
     */
    open fun orderCards(did: DeckId) {
        col.backend.sortDeck(deckId = did, randomize = false)
    }

    /**
     * @param newc Extra number of NEW cards to see today in selected deck
     * @param rev Extra number of REV cards to see today in selected deck
     */
    open fun extendLimits(
        newc: Int,
        rev: Int,
    ) {
        col.backend.extendLimits(
            deckId = col.decks.selected(),
            newDelta = newc,
            reviewDelta = rev,
        )
    }

    /**
     * Rebuilds a filtered deck.
     * @param did id of deck to rebuild. 0 means current deck.
     */
    @LibAnkiAlias("rebuild_filtered_deck")
    fun rebuildFilteredDeck(did: DeckId) = col.backend.rebuildFilteredDeck(did)

    /**
     * Removes all cards from a filtered deck.
     * @param did id of deck to empty. 0 means current deck.
     */
    @LibAnkiAlias("empty_filtered_deck")
    fun emptyFilteredDeck(did: DeckId) = col.backend.emptyFilteredDeck(did)

    /**
     * Gets the filtered deck with given [did] or creates a new one if [did] = 0.
     */
    @LibAnkiAlias("get_or_create_filtered_deck")
    fun getOrCreateFilteredDeck(did: DeckId): FilteredDeckForUpdate = col.backend.getOrCreateFilteredDeck(did = did)

    @LibAnkiAlias("add_or_update_filtered_deck")
    fun addOrUpdateFilteredDeck(input: FilteredDeckForUpdate) = col.backend.addOrUpdateFilteredDeck(input)

    @LibAnkiAlias("filtered_deck_order_labels")
    fun filteredDeckOrderLabels() = col.backend.filteredDeckOrderLabels()

    fun deckDueTree(): DeckNode = deckTree(true)

    /**
     * Returns a tree of decks with counts. If [topDeckId] is provided, only the according subtree is
     * returned.
     *
     * // TODO look into combining this method with parameterless deckDueTree
     */
    @LibAnkiAlias("deck_due_tree")
    fun deckDueTree(topDeckId: DeckId? = null): DeckTreeNode? {
        val tree = col.backend.deckTree(now = time.intTime())
        if (topDeckId != null) {
            return col.decks.findDeckInTree(tree, topDeckId)
        }
        return tree
    }

    /**
     * Returns the root node of the tree of decks.
     *
     * Note: [includeCounts] also affects which collapsed/expanded state is used:
     * - If true: computes card counts and uses the study/reviewer collapsed state.
     * - If false: skips counts and uses the browser collapsed state.
     *
     * @param includeCounts a flag which helps decide whether we calculate counts of cards and which state to use among the Reviewer and Browser.
     * @return The root node of the deckTree.
     */
    fun deckTree(includeCounts: Boolean): DeckNode = DeckNode(col.backend.deckTree(now = if (includeCounts) time.intTime() else 0), "")

    fun deckLimit(): String = Utils.ids2str(col.decks.active())

    fun congratulationsInfo(): CongratsInfoResponse = col.backend.congratsInfo()

    fun haveManuallyBuried(): Boolean = congratulationsInfo().haveUserBuried

    fun haveBuriedSiblings(): Boolean = congratulationsInfo().haveSchedBuried

    @CheckResult
    fun customStudy(request: CustomStudyRequest): OpChanges = col.backend.customStudy(request)

    @CheckResult
    fun customStudyDefaults(deckId: DeckId): CustomStudyDefaultsResponse = col.backend.customStudyDefaults(deckId)

    @CheckResult
    fun repositionDefaults(): RepositionDefaultsResponse = col.backend.repositionDefaults()

    @LibAnkiAlias("active_decks")
    fun activeDecks(): List<DeckId> = col.db.queryLongList("SELECT id FROM active_decks")

    /**
     * @return Number of new card in current deck and its descendants. Capped at [REPORT_LIMIT]
     */
    @Suppress("ktlint:standard:max-line-length")
    fun totalNewForCurrentDeck(): Int =
        col.db.queryScalar(
            "SELECT count() FROM cards WHERE id IN (SELECT id FROM cards WHERE did IN ${deckLimit()} AND queue = ${QueueType.New.code} LIMIT ?)",
            REPORT_LIMIT,
        )

    fun studiedToday(): String = col.backend.studiedToday()

    /**
     * @return Number of days since creation of the collection.
     */
    open val today: Int
        get() = timingToday().daysElapsed

    /**
     * @return Timestamp of when the day ends. Takes into account hour at which day change for anki and timezone
     */
    open val dayCutoff: EpochSeconds
        get() = timingToday().nextDayAt

    private fun timingToday(): SchedTimingTodayResponse = col.backend.schedTimingToday()

    /** true if there are any rev cards due.  */
    @Suppress("ktlint:standard:max-line-length")
    open fun revDue() =
        col.db
            .queryScalar(
                """SELECT 1 FROM cards WHERE did IN ${deckLimit()} AND queue = ${QueueType.Rev.code} AND due <= ? LIMIT 1""",
                today,
            ) != 0

    /** true if there are any new cards due.  */
    @Suppress("ktlint:standard:max-line-length")
    open fun newDue(): Boolean =
        col.db.queryScalar("SELECT 1 FROM cards WHERE did IN ${deckLimit()} AND queue = ${QueueType.New.code} LIMIT 1") !=
            0

    /** Rates used by [eta]. Rebuilt when [eta] is called with `reload = true` or when the active decks change. */
    private var etaModel: EtaModel? = null

    /**
     * Return an estimate, in minutes, for how long it will take to complete all the reps in `counts`.
     *
     * The estimate is built from the revlog:
     * - Rates are computed for the active deck(s) only (the revlog has no deck id, so cards are joined from the
     *   `cards` table). When a deck has little history, its numbers are pulled toward the whole-collection average.
     * - The average time per rep ignores the fastest and slowest 5%, and recent reps weigh more than old ones.
     *   The most recent [ETA_MAX_REPS] reps of each kind (at most [ETA_MAX_AGE_DAYS] days old) are used.
     * - How many reps a new card needs is measured from the revlog instead of being assumed.
     * - If FSRS is enabled, the chance of failing each due review card comes from its memory state.
     * - The result is multiplied by the overhead measured in past sessions (time between answers that the revlog
     *   `time` column does not include).
     * - If there is no revlog data to work with, reasonable defaults are used instead of predicting 0 minutes.
     *
     * For efficiency, and to maintain the same rates for a review session, the rates are cached and reused until a
     * reload is forced or the active decks change.
     *
     * @param counts An array of [new, lrn, rev] counts from the scheduler's counts() method.
     * @param reload Force rebuild of estimator rates using the revlog.
     */
    fun eta(
        counts: Counts,
        reload: Boolean = true,
    ): Int {
        val scope = deckLimit()
        val cached = etaModel
        val model =
            if (reload || cached == null || cached.scope != scope) {
                buildEtaModel(scope).also { etaModel = it }
            } else {
                cached
            }

        // Time for the reps we already know about, based on the historical average duration per rep.
        // A new card needs `repsPerNew` reps in total (first look + learning steps + failed steps).
        val newTotal = model.newTimeMs * model.repsPerNew * counts.new
        val lrnTotal = model.relrnTimeMs * counts.lrn
        val revTotal = model.revTimeMs * counts.rev

        // Review cards that will fail today and go to relearning. With FSRS, use the per-card forgetting
        // probability; otherwise use the historical failure rate.
        val revFailRate = model.fsrsReviewFailRate ?: (1 - model.revSuccess)
        val toRelrn =
            ceil((1 - model.relrnSuccess) * counts.lrn).toInt() +
                ceil(revFailRate * counts.rev).toInt()

        // Every card that goes to relearning needs one rep, and each rep fails with probability (1 - success), which
        // needs another rep, and so on: toRelrn * (1 + f + f^2 + ...) = toRelrn / success.
        // The success rate is capped from below so that this stays finite (it is 0 if there is no history).
        val relrnSuccess = max(model.relrnSuccess, ETA_MIN_RELEARN_SUCCESS)
        val futureReps = toRelrn / relrnSuccess
        val futureRelrnTotal = model.relrnTimeMs * futureReps

        val answeringMs = newTotal + lrnTotal + revTotal + futureRelrnTotal
        return (answeringMs * model.overhead / 60000).roundToLong().toInt()
    }

    private fun buildEtaModel(scope: String): EtaModel {
        val sinceMs = (dayCutoff - ETA_MAX_AGE_DAYS * SECONDS_PER_DAY) * 1000

        // revlog types: 0 = learn (cards that were new), 1 = review, 2 = relearn, 3 = filtered deck / cram
        fun load(types: String): Pair<EtaRepStats, EtaRepStats> =
            Pair(
                summarizeEtaReps(queryEtaReps(types, scope, sinceMs)),
                summarizeEtaReps(queryEtaReps(types, null, sinceMs)),
            )

        fun timeOf(
            local: EtaRepStats,
            global: EtaRepStats,
        ) = blendEta(local.timeMs, local.reps, global.timeMs, global.reps, ETA_DEFAULT_TIME_MS)

        fun successOf(
            local: EtaRepStats,
            global: EtaRepStats,
        ) = blendEta(local.successRate, local.reps, global.successRate, global.reps, ETA_DEFAULT_SUCCESS)

        val (newLocal, newGlobal) = load("0")
        val (revLocal, revGlobal) = load("1,3")
        val (relrnLocal, relrnGlobal) = load("2")

        // Average number of "learn" reps per card that was new, measured per card instead of assuming 1 + 1.
        fun repsPerCard(s: EtaRepStats) = if (s.cards > 0) s.reps.toDouble() / s.cards else 0.0
        val repsPerNew =
            blendEta(
                repsPerCard(newLocal),
                newLocal.cards,
                repsPerCard(newGlobal),
                newGlobal.cards,
                ETA_DEFAULT_REPS_PER_NEW,
            ).coerceIn(1.0, ETA_MAX_REPS_PER_NEW)

        return EtaModel(
            scope = scope,
            newTimeMs = timeOf(newLocal, newGlobal),
            repsPerNew = repsPerNew,
            revTimeMs = timeOf(revLocal, revGlobal),
            revSuccess = successOf(revLocal, revGlobal),
            relrnTimeMs = timeOf(relrnLocal, relrnGlobal),
            relrnSuccess = successOf(relrnLocal, relrnGlobal),
            overhead = sessionOverheadFactor(sinceMs),
            fsrsReviewFailRate = fsrsReviewFailRate(scope),
        )
    }

    /**
     * @param types comma separated revlog types, e.g. "1,3"
     * @param scope deck ids as "(1,2,3)" to keep only reps of cards in those decks, or null for the whole collection
     * @param sinceMs ignore revlog entries older than this timestamp (milliseconds)
     * @return the most recent reps first, at most [ETA_MAX_REPS]
     */
    @Suppress("ktlint:standard:max-line-length")
    private fun queryEtaReps(
        types: String,
        scope: String?,
        sinceMs: Long,
    ): List<EtaRep> {
        val sql =
            buildString {
                append("SELECT r.time, r.ease, r.cid FROM revlog r ")
                if (scope != null) append("JOIN cards c ON c.id = r.cid ")
                append("WHERE r.type IN ($types) AND r.time > 0 AND r.id > ? ")
                if (scope != null) append("AND (c.did IN $scope OR c.odid IN $scope) ")
                append("ORDER BY r.id DESC LIMIT $ETA_MAX_REPS")
            }
        val reps = ArrayList<EtaRep>()
        col.db.query(sql, sinceMs).use { cur ->
            while (cur.moveToNext()) {
                reps.add(EtaRep(timeMs = cur.getLong(0).toDouble(), success = cur.getInt(1) > 1, cardId = cur.getLong(2)))
            }
        }
        return reps
    }

    /** Recency weighted success rate, and recency weighted time with the fastest and slowest reps dropped. */
    private fun summarizeEtaReps(reps: List<EtaRep>): EtaRepStats {
        if (reps.isEmpty()) return EtaRepStats(0.0, 0.0, 0, 0)
        // `reps` is newest first, so the index is the age of the rep
        val weights = DoubleArray(reps.size) { 0.5.pow(it / ETA_HALF_LIFE_REPS) }

        var weightSum = 0.0
        var successSum = 0.0
        for (i in reps.indices) {
            weightSum += weights[i]
            if (reps[i].success) successSum += weights[i]
        }

        val byTime = reps.indices.sortedBy { reps[it].timeMs }
        val trim = if (reps.size >= ETA_MIN_REPS_TO_TRIM) (reps.size * ETA_TRIM_FRACTION).toInt() else 0
        var keptWeight = 0.0
        var keptTime = 0.0
        for (i in byTime.subList(trim, byTime.size - trim)) {
            keptWeight += weights[i]
            keptTime += weights[i] * reps[i].timeMs
        }
        return EtaRepStats(
            timeMs = keptTime / keptWeight,
            successRate = successSum / weightSum,
            reps = reps.size,
            cards = reps.map { it.cardId }.distinct().size,
        )
    }

    /** Pull [local] toward [global] (or [default] if there is no global data) when [localCount] is small. */
    private fun blendEta(
        local: Double,
        localCount: Int,
        global: Double,
        globalCount: Int,
        default: Double,
    ): Double {
        val prior = if (globalCount > 0) global else default
        if (localCount == 0) return prior
        val weight = localCount / (localCount + ETA_PRIOR_STRENGTH)
        return weight * local + (1 - weight) * prior
    }

    /**
     * The revlog `time` of a rep only covers the time spent looking at the card. This measures, over recent
     * sessions (reps less than 5 minutes apart), how much longer the sessions really took than the sum of those
     * times. 1.0 means no overhead.
     */
    @Suppress("ktlint:standard:max-line-length")
    private fun sessionOverheadFactor(sinceMs: Long): Double {
        val ids = ArrayList<Long>()
        val times = ArrayList<Long>()
        col.db
            .query(
                "SELECT id, time FROM revlog WHERE type IN (0, 1, 2, 3) AND time > 0 AND id > ? ORDER BY id DESC LIMIT $ETA_OVERHEAD_MAX_REPS",
                sinceMs,
            ).use { cur ->
                while (cur.moveToNext()) {
                    ids.add(cur.getLong(0))
                    times.add(cur.getLong(1))
                }
            }
        ids.reverse()
        times.reverse()

        var wallMs = 0.0
        var activeMs = 0.0
        var sessionStart = 0
        for (i in 1..ids.size) {
            val sessionEnds = i == ids.size || ids[i] - ids[i - 1] > ETA_SESSION_GAP_MS
            if (!sessionEnds) continue
            if (i - sessionStart >= ETA_MIN_SESSION_REPS) {
                // the first card was already on screen `times[sessionStart]` ms before it was answered
                wallMs += (ids[i - 1] - ids[sessionStart] + times[sessionStart]).toDouble()
                for (j in sessionStart until i) activeMs += times[j]
            }
            sessionStart = i
        }
        if (activeMs <= 0.0) return 1.0
        return (wallMs / activeMs).coerceIn(1.0, ETA_MAX_OVERHEAD)
    }

    /**
     * With FSRS, every review card has a memory state (stability `s`) in its `data` column, from which the chance
     * of remembering it today follows from the forgetting curve: R = (1 + factor * t / s) ^ -decay,
     * with factor = 0.9 ^ (-1 / decay) - 1 and t the days since the last review.
     *
     * @return the average chance of failing the review cards that are due, or null if FSRS is off or there are
     * too few cards with a memory state
     */
    @Suppress("ktlint:standard:max-line-length")
    private fun fsrsReviewFailRate(scope: String): Double? {
        val fsrsEnabled = runCatching { col.config.get<Boolean>("fsrs") }.getOrNull() == true
        if (!fsrsEnabled) return null

        val todayDay = today
        var failureSum = 0.0
        var cards = 0
        col.db
            .query(
                "SELECT ivl, due, data FROM cards WHERE did IN $scope AND odid = 0 AND queue = ${QueueType.Rev.code} AND due <= ? AND data != '' LIMIT $ETA_MAX_FSRS_CARDS",
                todayDay,
            ).use { cur ->
                while (cur.moveToNext()) {
                    val ivl = cur.getInt(0)
                    val due = cur.getInt(1)
                    val json = runCatching { JSONObject(cur.getString(2)) }.getOrNull() ?: continue
                    val stability = json.optDouble("s", Double.NaN)
                    if (stability.isNaN() || stability <= 0.0) continue
                    val decay = abs(json.optDouble("decay", 0.5)).coerceIn(0.1, 0.8)
                    val elapsedDays = max(0, todayDay - (due - ivl))
                    val factor = 0.9.pow(-1.0 / decay) - 1.0
                    val recall = (1.0 + factor * elapsedDays / stability).pow(-decay)
                    failureSum += 1.0 - recall
                    cards++
                }
            }
        if (cards < ETA_MIN_FSRS_CARDS) return null
        return (failureSum / cards).coerceIn(0.01, 0.6)
    }

    /** Used only by V1/V2, and unit tests.
     * @param card A random card
     * @return The conf of the deck of the card.
     */
    fun cardConf(card: Card): DeckConfig = col.decks.configDictForDeckId(card.did)

    /*
      Next time reports ********************************************************
     ***************************************
     */

    /**
     * Return the next interval for a card and ease as a string.
     *
     * For a given card and ease, this returns a string that shows when the card will be shown again when the
     * specific ease button (AGAIN, GOOD etc.) is touched. This uses unit symbols like “s” rather than names
     * (“second”), like Anki desktop.
     *
     * @param context The app context, used for localization
     * @param card The card being reviewed
     * @param rating The button number (easy, good etc.)
     * @return A string like “1 min” or “1.7 mo”
     */
    open fun nextIvlStr(
        card: Card,
        rating: Rating,
    ): String {
        val secs = nextIvl(card, rating)
        return col.backend.formatTimespan(secs.toFloat(), FormatTimespanRequest.Context.ANSWER_BUTTONS)
    }

    fun learnAheadSeconds(): Int = col.config.get("collapseTime") ?: 1200

    fun timeboxSecs(): Int = col.config.get("timeLim") ?: 0
}

const val REPORT_LIMIT = 99999

private fun stateFromEase(
    states: SchedulingStates,
    rating: Rating,
): SchedulingState =
    when (rating) {
        Rating.AGAIN -> states.again
        Rating.HARD -> states.hard
        Rating.GOOD -> states.good
        Rating.EASY -> states.easy
        Rating.UNRECOGNIZED -> TODO("invalid ease")
    }

private fun intervalForState(state: SchedulingState): Long =
    when (state.kindCase) {
        SchedulingState.KindCase.NORMAL -> intervalForNormalState(state.normal)
        SchedulingState.KindCase.FILTERED -> intervalForFilteredState(state.filtered)
        SchedulingState.KindCase.KIND_NOT_SET, null -> TODO("invalid scheduling state")
    }

private fun intervalForNormalState(normal: SchedulingState.Normal): Long =
    when (normal.kindCase) {
        SchedulingState.Normal.KindCase.NEW -> 0
        SchedulingState.Normal.KindCase.LEARNING -> normal.learning.scheduledSecs.toLong()
        SchedulingState.Normal.KindCase.REVIEW -> normal.review.scheduledDays.toLong() * 86400
        SchedulingState.Normal.KindCase.RELEARNING ->
            normal.relearning.learning.scheduledSecs
                .toLong()
        SchedulingState.Normal.KindCase.KIND_NOT_SET, null -> TODO("invalid normal state")
    }

private fun intervalForFilteredState(filtered: SchedulingState.Filtered): Long =
    when (filtered.kindCase) {
        SchedulingState.Filtered.KindCase.PREVIEW -> filtered.preview.scheduledSecs.toLong()
        SchedulingState.Filtered.KindCase.RESCHEDULING -> intervalForNormalState(filtered.rescheduling.originalState)
        SchedulingState.Filtered.KindCase.KIND_NOT_SET, null -> TODO("invalid filtered state")
    }

fun Collection.computeFsrsParamsRaw(input: ByteArray): ByteArray = backend.computeFsrsParamsRaw(input = input)

fun Collection.computeOptimalRetentionRaw(input: ByteArray): ByteArray = backend.computeOptimalRetentionRaw(input = input)

fun Collection.evaluateParamsRaw(input: ByteArray): ByteArray = backend.evaluateParamsRaw(input = input)

fun Collection.simulateFsrsReviewRaw(input: ByteArray): ByteArray = backend.simulateFsrsReviewRaw(input = input)
