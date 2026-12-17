import Scholasticism.Lombard.RelationsAndKnowledge
namespace Lombard

/-- I.37.1–4. A creature without sanctifying grace witnesses the difference between the two modes of presence. -/
theorem presence_exceeds_gracious_indwelling {Creature : Type}
    (unsanctified : Creature)
    (present indwells graced : Creature → Prop)
    (everywhere : ∀ c, present c)
    (gracious : ∀ c, indwells c → graced c)
    (ungraced : ¬ graced unsanctified) :
    ∃ c, present c ∧ ¬ indwells c := by
  exact ⟨unsanctified, everywhere unsanctified, fun h => ungraced (gracious unsanctified h)⟩

/-- I.37.5–9. The second sense of local requires absence from some place, even for an incorporeal substance. -/
theorem universal_presence_excludes_local_limitation {Place : Type}
    (present : Place → Prop)
    (bounded : Prop)
    (everywhere : ∀ p, present p)
    (circumscription : bounded → ∃ p, ¬ present p) :
    ¬ bounded := by
  intro h
  obtain ⟨p, absent⟩ := circumscription h
  exact absent (everywhere p)

/-- I.38.1–2. Factivity is necessary conditionally; an alternative event need not preserve the actual content of foreknowledge. -/
theorem foreknowledge_is_infallible_in_each_circumstance {Circumstance : Type}
    (actual : Circumstance)
    (foreknown occurs : Circumstance → Prop)
    (factive : ∀ w, foreknown w → occurs w)
    (actualKnowledge : foreknown actual)
    (contingency : ∃ w, ¬ occurs w) :
    occurs actual ∧ (∃ w, ¬ occurs w ∧ ¬ foreknown w) := by
  obtain ⟨w, fails⟩ := contingency
  exact ⟨factive actual actualKnowledge, w, fails, fun h => fails (factive w h)⟩

/-- I.39.1–4. Vary the history of what is done while comparing times within a fixed history. -/
theorem counterfactual_knowledge_is_not_acquisition_in_time {History Time : Type}
    (actual other : History)
    (occurs : History → Prop)
    (known : History → Time → Prop)
    (absent : ¬ occurs actual)
    (alternative : occurs other)
    (eternalKnowledge : ∀ h, occurs h → ∀ t, known h t) :
    actual ≠ other ∧ ¬ (∃ t, ¬ known other t) := by
  constructor
  · intro same
    exact absent (same ▸ alternative)
  · rintro ⟨t, unknown⟩
    exact unknown (eternalKnowledge other alternative t)

/-- I.40.1. Keeping election fixed in the same providential order rules out loss in that order. -/
theorem election_excludes_joint_loss {Order Person : Type}
    (elect saved lost : Order → Person → Prop)
    (effect : ∀ w p, elect w p → saved w p)
    (ends : ∀ w p, saved w p → ¬ lost w p) :
    ¬ (∃ w p, elect w p ∧ lost w p) := by
  rintro ⟨w, p, chosen, loss⟩
  exact ends w p (effect w p chosen) loss

/-- I.40.2. The two objects of reprobation fall under different relations. -/
theorem foreseen_fault_and_prepared_punishment_are_distinct {Object : Type}
    (fault penalty : Object)
    (foreseen prepared : Object → Prop)
    (foreknowledge : foreseen fault)
    (noAuthor : ¬ prepared fault)
    (justice : prepared penalty) :
    fault ≠ penalty ∧ (∃ x, foreseen x ∧ ¬ prepared x) := by
  exact ⟨fun h => noAuthor (h ▸ justice), fault, foreknowledge, noAuthor⟩

/-- I.41.1–2. The priority at issue is explanatory, not temporal. -/
theorem received_faith_cannot_be_anterior_merit_of_election {Ground : Type}
    (faith election : Ground)
    (prior : Ground → Ground → Prop)
    (gift : prior election faith)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    (irreflexive : ∀ x, ¬ prior x x) :
    ¬ prior faith election := by
  exact fun merit => irreflexive election (transitive election faith election gift merit)

/-- I.41.3. The condition of futurity can cease while knowledge of the event remains. -/
theorem past_event_remains_known_without_future_tense {Time : Type}
    (later : Time)
    (known future foreknown : Time → Prop)
    (knowledge : ∀ t, known t)
    (past : ¬ future later)
    (tense : ∀ t, foreknown t → future t) :
    known later ∧ ¬ foreknown later := by
  exact ⟨knowledge later, fun h => past (tense later h)⟩

/-- I.42.1–3. Distinguish the active range of works from a subject’s vulnerability to corruption. -/
theorem incorruptibility_is_compatible_with_active_omnipotence {Work : Type}
    (wills canDo : Work → Prop)
    (corruptible suffersDefect : Prop)
    (efficacy : ∀ a, wills a → canDo a)
    (passivity : corruptible → suffersDefect)
    (perfection : ¬ suffersDefect) :
    (∀ a, wills a → canDo a) ∧ ¬ corruptible := by
  exact ⟨efficacy, fun h => perfection (passivity h)⟩

/-- I.43, single chapter. Augustine distinguishes raising Lazarus bodily from the possible spiritual restoration of Judas. -/
theorem possible_restoration_of_judas_exceeds_actual_works {Work : Type}
    (restoreJudas : Work)
    (canDo done : Work → Prop)
    (possibleRestoration : canDo restoreJudas)
    (unexercised : ¬ done restoreJudas) :
    (∃ w, canDo w ∧ ¬ done w) ∧ ¬ (∀ w, canDo w → done w) := by
  exact ⟨⟨restoreJudas, possibleRestoration, unexercised⟩, fun h => unexercised (h restoreJudas possibleRestoration)⟩

/-- I.44.1. A difference in the order of products does not rank the divine manner of producing them. -/
theorem better_effect_does_not_require_a_better_manner {Work Manner : Type}
    (actual better : Work)
    (superior : Work → Work → Prop)
    (manner : Work → Manner)
    (perfect : Manner)
    (improvement : superior better actual)
    (strict : ∀ w, ¬ superior w w)
    (mannerOfAct : ∀ w, manner w = perfect) :
    better ≠ actual ∧ manner better = manner actual := by
  exact ⟨fun h => strict actual (h ▸ improvement), (mannerOfAct better).trans (mannerOfAct actual).symm⟩

/-- I.44.2. The same resurrection appears as future and completed when named at different times. -/
theorem one_power_under_changed_tenses {Description Event Power : Type}
    (future past : Description)
    (eventOf : Description → Event)
    (powerOf : Event → Power)
    (resurrection : Event)
    (anticipated : eventOf future = resurrection)
    (accomplished : eventOf past = resurrection) :
    powerOf (eventOf future) = powerOf (eventOf past) := by
  exact congrArg powerOf (anticipated.trans accomplished.symm)

/-- I.45.1–7. The uncompleted sacrifice discriminates command from efficacious willing. -/
theorem command_to_abraham_is_not_a_decree_of_completion {Action : Type}
    (immolation : Action)
    (commands decrees occurs : Action → Prop)
    (test : commands immolation)
    (spared : ¬ occurs immolation)
    (efficacy : ∀ a, decrees a → occurs a) :
    (∃ a, commands a ∧ ¬ decrees a) ∧ ¬ (∀ a, commands a → decrees a) := by
  have noDecree := fun h => spared (efficacy immolation h)
  exact ⟨⟨immolation, test, noDecree⟩, fun h => noDecree (h immolation test)⟩

/-- I.46.1–7. Two reductios preserve the middle case of a permitted evil. -/
theorem permission_excludes_authorship_and_effective_prevention {Action : Type}
    (evil : Action)
    (occurs wills prevents authors : Action → Prop)
    (actual : occurs evil)
    (notAuthor : ¬ authors evil)
    (positiveWill : ∀ a, wills a → authors a)
    (prevention : ∀ a, prevents a → ¬ occurs a) :
    ¬ wills evil ∧ ¬ prevents evil := by
  exact ⟨fun h => notAuthor (positiveWill evil h), fun h => prevention evil h actual⟩

/-- I.47.1–3. The two outcomes make different contributions to the fulfillment of the providential order. -/
theorem reward_or_judgment_fulfils_the_order {Agent : Type}
    (obeys rewarded judged orderFulfilled : Agent → Prop)
    (obedience : ∀ p, obeys p → rewarded p)
    (disobedience : ∀ p, ¬ obeys p → judged p)
    (rewardOrder : ∀ p, rewarded p → orderFulfilled p)
    (justiceOrder : ∀ p, judged p → orderFulfilled p) :
    ∀ p, orderFulfilled p := by
  intro p
  by_cases h : obeys p
  · exact rewardOrder p (obedience p h)
  · exact justiceOrder p (disobedience p h)

/-- I.48.1–4. The two sons are counterexamples in opposite directions. -/
theorem agreement_on_outcome_does_not_measure_good_will {Agent Outcome : Type}
    (dutiful impious : Agent)
    (outcome : Agent → Outcome)
    (ordained : Outcome)
    (good : Agent → Prop)
    (pious : good dutiful)
    (spares : outcome dutiful ≠ ordained)
    (corrupt : ¬ good impious)
    (agrees : outcome impious = ordained) :
    (¬ (∀ p, outcome p = ordained → good p)) ∧ ¬ (∀ p, good p → outcome p = ordained) := by
  exact ⟨fun h => corrupt (h impious agrees), fun h => spares (h dutiful pious)⟩

end Lombard
