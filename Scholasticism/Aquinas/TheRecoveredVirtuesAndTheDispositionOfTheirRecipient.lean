import Scholasticism.Lombard.CardinalVirtuesAndFearArguments
import Scholasticism.Aquinas.TertiaRestorationAndParts
import Scholasticism.Aquinas.TheMeasureOfIngratitudeAndTheEndOfAnAct

namespace Aquinas.TheRecoveredVirtuesAndTheDispositionOfTheirRecipient

/-- III.89.1, arg. 1. The first objection assumes that restoration would make the habit of penance the cause of all the habits. III.85.6 places faith among its explanatory principles. -/
theorem a_habit_which_presupposes_faith_cannot_be_the_first_explanatory_cause_of_every_virtue
    {H : Type}
    (penance faith : H)
    (dependsOn : H → H → Prop)
    (first : H → Prop)
    (principle : dependsOn penance faith)
    (priority : ∀ h, first h → ¬ (∃ x, dependsOn h x)) :
    ¬ first penance := Aquinas.DivineMotionAndTwoOrdersOfPriorityInConversion.having_an_explanatory_principle_in_faith_hope_and_charity_excludes_absolute_priority_among_virtues penance faith dependsOn first principle priority

/-- III.89.1, ad 1. The reply distinguishes sacramental causality from the habit, itself an effect of grace. Two habits can thus share a cause without one having to produce the other. -/
theorem the_sacramental_cause_of_grace_can_restore_both_the_habit_of_penance_and_the_virtues_it_presupposes
    {H : Type}
    (penance faith : H)
    (sacrament givesGrace : Prop)
    (restored : H → Prop)
    (fromGrace : H → Prop)
    (celebrated : sacrament)
    (instrumental : sacrament → givesGrace)
    (habits : fromGrace penance ∧ fromGrace faith)
    (root : ∀ h, fromGrace h → givesGrace → restored h) :
    restored penance ∧ restored faith := ⟨root _ habits.1 (instrumental celebrated),root _ habits.2 (instrumental celebrated)⟩

/-- III.89.1, arg. 2. The objection invokes Augustine on God as giver of the virtues. Classing contrition among human acts excludes its being their principal author under the proposed account. -/
theorem a_human_act_cannot_be_the_principal_source_of_an_infused_virtue_on_the_objections_divine_source_premise
    {A : Type}
    (contrition : A)
    (human principal : A → Prop)
    (voluntary : human contrition)
    (giver : ∀ a, human a → ¬ principal a) :
    human contrition ∧ ¬ principal contrition := ⟨voluntary,giver _ voluntary⟩

/-- III.89.1, ad 2. The keys exercise instrumental causality. Contrition disposes the recipient at the giving of grace, while subsequent acts proceed from a grace already possessed. This differentiates the two roles of human acts. -/
theorem the_first_act_can_dispose_to_grace_while_the_following_acts_flow_from_the_grace_already_received
    {A : Type}
    (contrition satisfaction : A)
    (first later disposes flowsFromGrace : A → Prop)
    (graceGiven : Prop)
    (acts : first contrition ∧ later satisfaction)
    (contrite : ∀ a, first a → disposes a)
    (instrument : disposes contrition → graceGiven)
    (after : ∀ a, graceGiven → later a → flowsFromGrace a) :
    disposes contrition ∧ graceGiven ∧ flowsFromGrace satisfaction := by
  have d := contrite _ acts.1
  have g := instrument d
  exact ⟨d,g,after _ g acts.2⟩

/-- III.89.1, arg. 3. The objection reads delight and ease as excluding any difficulty in the performance of a just act. That reading would rule out the habit in a struggling penitent. -/
theorem the_penitents_difficulty_would_disprove_the_virtue_if_its_presence_excluded_every_impediment_to_action
    {P : Type}
    (penitent : P)
    (difficulty restored : P → Prop)
    (struggles : difficulty penitent)
    (reading : ∀ p, restored p → ¬ difficulty p) :
    ¬ restored penitent := fun h => reading _ h struggles

/-- III.89.1, ad 3. III.86.5 distinguished weakened dispositions from a ruling fault. Adding their effect on the execution of good acts supplies Aquinas’s answer to the objection from difficulty. -/
theorem a_lingering_inclination_can_explain_difficulty_in_acting_while_the_fault_no_longer_governs_the_reconciled_person
    {P : Type}
    (person : P)
    (reunited turnedAway trace weakened dominates difficulty : P → Prop)
    (conversion : reunited person)
    (direction : ∀ p, reunited p → ¬ turnedAway p)
    (remains : trace person)
    (weakness : ∀ p, reunited p → trace p → weakened p)
    (governance : ∀ p, weakened p → ¬ dominates p)
    (obstacle : ∀ p, trace p → difficulty p) :
    ¬ turnedAway person ∧ difficulty person ∧ ¬ dominates person := by
  have h := Aquinas.TheGroundsOfLiabilityAndTheRemnantsOfHabit.a_disposition_from_previous_acts_can_remain_after_pardon_without_governing_the_newly_reconciled_person person reunited turnedAway trace weakened dominates conversion direction remains weakness governance
  exact ⟨h.1,obstacle _ h.2.1,h.2.2.2⟩

/-- III.89.1, s. c.. Ambrose identifies the robe with wisdom. Aquinas pairs this reading of Luke with Wisdom 8:7, whose sobriety and virtue designate temperance and fortitude as in Lombard III.33. The deduction identifies the four named virtues, with the universal extension in the determination. -/
theorem the_robe_interpreted_as_wisdom_and_the_four_virtues_named_in_wisdom_yield_four_distinct_senses_in_which_the_son_receives_a_gift
    {N V : Type}
    (sobriety prudence justice virtue : N)
    (temperance prudential just strength : V)
    (signifies : N → V)
    (cited : N → Prop)
    (robe wisdom : Prop)
    (receives : V → Prop)
    (terms : cited sobriety ∧ cited prudence ∧ cited justice ∧ cited virtue)
    (first : signifies sobriety = temperance)
    (second : signifies prudence = prudential)
    (third : signifies justice = just)
    (fourth : signifies virtue = strength)
    (givenRobe : robe)
    (ambrose : robe → wisdom)
    (gift : ∀ v, wisdom → (∃ n, cited n ∧ signifies n = v) → receives v) :
    receives temperance ∧ receives prudential ∧ receives just ∧ receives strength := by
  have h := Lombard.the_four_virtues_in_wisdom_can_be_recovered_under_two_different_latin_names sobriety prudence justice virtue temperance prudential just strength signifies cited terms first second third fourth
  have w := ambrose givenRobe
  exact ⟨gift _ w h.1,gift _ w h.2.1,gift _ w h.2.2.1,gift _ w h.2.2.2⟩

/-- III.89.1, co.. The remission of faults leads to infusion of grace, then to the gifts rooted in it. The scope includes every infused virtue; a premise about acquired habits would be additional. -/
theorem the_infusion_required_by_pardon_entails_recovery_of_each_virtue_which_derives_from_that_root
    {P V : Type}
    (person : P)
    (restored pardoned grace : P → Prop)
    (infused : V → Prop)
    (possesses : P → V → Prop)
    (penance : restored person)
    (remission : ∀ p, restored p → pardoned p)
    (necessity : ∀ p, pardoned p → grace p)
    (commonRoot : ∀ p v, grace p → infused v → possesses p v) :
    ∀ v, infused v → possesses person v := Aquinas.Tertia.the_common_root_of_infused_virtues_explains_why_they_are_restored_together P V person restored grace infused possesses penance (fun p h => necessity _ (remission p h)) commonRoot

end Aquinas.TheRecoveredVirtuesAndTheDispositionOfTheirRecipient
