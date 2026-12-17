import Scholasticism.Aquinas.RightLawAndRelationsBetweenPersonsDisputed
import Scholasticism.Aquinas.JusticeAsVirtue
import Scholasticism.Aquinas.MoralJustification

namespace Aquinas.TheHabitOfJusticeAndItsRelationToAnotherDisputed

/-- II-II.58.1, arg. 1. The objector contrasts the two customary references of will with the Aristotelian definition of justice as a habit. -/
theorem if_will_stands_only_for_a_power_or_its_act_the_objection_excludes_identification_with_a_habit
    {E : Type}
    (power act habit : E → Prop)
    (will : E)
    (reading : power will ∨ act will)
    (distinction : ∀ e, habit e → ¬ power e ∧ ¬ act e) :
    ¬ habit will := fun h => reading.elim (distinction will h).1 (distinction will h).2

/-- II-II.58.1, arg. 2. The objection argues from the possibility of a perverse will against identifying any willing whatsoever with rectitude. -/
theorem one_perverse_volition_disproves_the_identification_of_volition_as_such_with_its_rectitude
    {A : Type}
    (volition right : A → Prop)
    (perverse : A)
    (caseGiven : volition perverse ∧ ¬ right perverse) :
    ¬ (∀ a, volition a → right a) := fun h => caseGiven.2 (h perverse caseGiven.1)

/-- II-II.58.1, arg. 3. The objector understands the duration in the jurists’ definition as the unending duration of the very act of willing. -/
theorem restricting_perpetuity_to_an_act_enduring_forever_would_reserve_justice_to_god
    {P : Type}
    (just actEnduresForever : P → Prop)
    (god : P)
    (interpretation : ∀ p, just p → actEnduresForever p)
    (singularity : ∀ p, actEnduresForever p → p = god) :
    ∀ p, just p → p = god := fun p hp => singularity p (interpretation p hp)

/-- II-II.58.1, arg. 4. The objection’s redundancy claim follows on its reading of perpetuity as immutability of the act. -/
theorem when_perpetuity_entails_constancy_conjoining_constancy_adds_no_condition
    {P : Type}
    (perpetual steadfast : P → Prop)
    (agent : P)
    (proposedSense : ∀ p, perpetual p → steadfast p) :
    (perpetual agent ∧ steadfast agent) ↔ perpetual agent := ⟨And.left, fun h => ⟨h, proposedSense agent h⟩⟩

/-- II-II.58.1, arg. 5. The objection treats authoritative distribution as exhausting every mode of rendering a due. -/
theorem reserving_every_mode_of_giving_a_due_to_rulers_would_exclude_justice_in_a_subject
    {P : Type}
    (just rendersDue ruler : P → Prop)
    (subjectPerson : P)
    (jurist : ∀ p, just p → rendersDue p)
    (exclusivity : ∀ p, rendersDue p → ruler p)
    (subjectStanding : ¬ ruler subjectPerson) :
    ¬ just subjectPerson := fun h => subjectStanding (exclusivity subjectPerson (jurist subjectPerson h))

/-- II-II.58.1, arg. 6. The objector construes Augustine’s formula about serving God alone as an exclusion of neighborly obligations. -/
theorem reading_service_to_god_as_excluding_every_obligation_to_a_neighbor_would_restrict_justice_to_that_service
    {P : Type}
    (just servesGod rendersNeighborDue : P → Prop)
    (agent : P)
    (augustine : ∀ p, just p → servesGod p)
    (exclusiveReading : ∀ p, servesGod p → ¬ rendersNeighborDue p)
    (justice : just agent) :
    ¬ rendersNeighborDue agent := exclusiveReading agent (augustine agent justice)

/-- II-II.58.1, ad 1. Aquinas takes will here as the act. He compares the Augustinian description of faith by believing what is unseen. -/
theorem a_habit_specified_by_its_act_can_be_named_through_the_act_while_the_habit_and_act_remain_distinct
    {H A : Type}
    (actOf : H → A)
    (rendersDue : A → Prop)
    (habit : H)
    (specification : rendersDue (actOf habit)) :
    ∃ a, a = actOf habit ∧ rendersDue a := ⟨actOf habit, rfl, specification⟩

/-- II-II.58.1, ad 2. Aquinas attributes rectitude causally to justice as the habit through which the person wills and acts rightly. -/
theorem the_same_habit_can_be_a_principle_of_right_choice_and_of_right_performance
    {H A : Type}
    (choice work : H → A)
    (right : A → Prop)
    (justice : H)
    (rightChoice : right (choice justice))
    (execution : ∀ h, right (choice h) → right (work h)) :
    right (choice justice) ∧ right (work justice) := ⟨rightChoice, execution justice rightChoice⟩

/-- The first coordinate is the time of willing, the second the time to which the intention extends. -/
def presentUniversalIntention (timeOfWilling _ : Nat) : Prop := timeOfWilling = 0

/-- II-II.58.1, ad 3. The second coordinate varies freely although the act occurs only at zero. -/
theorem one_present_volition_can_intend_fair_dealing_at_every_future_time :
    (∀ future, presentUniversalIntention 0 future) ∧
    ¬ (∀ time, presentUniversalIntention time time) := by
  refine ⟨fun _ => rfl, fun perpetual => ?_⟩
  have contradiction : (1 : Nat) = 0 := perpetual 1
  omega

/-- II-II.58.1, ad 4. The jurists add constancy to identify perseverance in the purpose. The preceding example separates unrestricted content at formation from actual continuation. -/
theorem the_scope_of_an_initial_resolution_leaves_open_whether_the_agent_keeps_it_later
    {T C : Type}
    (intends : T → C → Prop)
    (first later : T)
    (dueCase : C)
    (originalPurpose : ∀ c, intends first c)
    (lapses : ¬ intends later dueCase) :
    (∀ c, intends first c) ∧ ¬ (∀ t c, intends t c) := ⟨originalPurpose, fun h => lapses (h later dueCase)⟩

/-- II-II.58.1, ad 5. Aquinas distinguishes the judge’s direction of payment from the subject’s actual performance. -/
theorem the_person_who_executes_a_just_order_can_render_the_due_without_issuing_the_order
    {P : Type}
    (directs executes rendersDue : P → Prop)
    (subjectPerson : P)
    (office : executes subjectPerson ∧ ¬ directs subjectPerson)
    (execution : ∀ p, executes p → rendersDue p) :
    rendersDue subjectPerson ∧ ¬ directs subjectPerson := ⟨execution subjectPerson office.1, office.2⟩

/-- II-II.58.1, ad 6. The earlier exposition of First John supplies the first side of Aquinas’s analogy. The extension to rendering a due in service of God is his subsequent comparison. -/
theorem the_command_to_love_a_brother_supplies_the_analogy_for_giving_neighbors_their_due_in_serving_god
    {P : Type}
    (lovesGod owesLoveOfBrother : P → Prop)
    (believer : P)
    (love : lovesGod believer)
    (john : ∀ p, lovesGod p → owesLoveOfBrother p) :
    owesLoveOfBrother believer := Aquinas.ThePrinciplesAndConsequencesOfCharityDisputed.first_johns_command_makes_love_of_the_brother_an_express_requirement_for_the_one_who_loves_god lovesGod owesLoveOfBrother believer love john

/-- II-II.58.2, arg. 1. The objection reads the justice through faith of Romans 3 as lacking an essential human recipient and tests the universal claim. -/
theorem identifying_the_justice_received_through_faith_with_every_use_of_justice_raises_the_objection_from_romans
    {J : Type}
    (calledJustice relatesPersons : J → Prop)
    (throughFaith : J)
    (paul : calledJustice throughFaith)
    (interpretation : ¬ relatesPersons throughFaith) :
    ¬ (∀ j, calledJustice j → relatesPersons j) := fun h => interpretation (h throughFaith paul)

/-- II-II.58.2, arg. 2. The objection combines Augustine’s statement about rule with its reading of Genesis 4 on the subordination of appetite. -/
theorem augustines_rule_of_governing_what_is_subject_to_the_person_includes_the_sensory_appetite_under_the_objections_reading
    {F : Type}
    (subjectToPerson mustBeRuled : F → Prop)
    (appetite : F)
    (genesis : subjectToPerson appetite)
    (augustine : ∀ f, subjectToPerson f → mustBeRuled f) :
    mustBeRuled appetite := augustine appetite genesis

/-- II-II.58.2, arg. 3. The objection supposes that justice toward another requires the other to coexist as long as the divine justice itself. -/
theorem requiring_a_coeternal_recipient_for_an_eternal_purpose_of_justice_conflicts_with_the_creatures_temporal_beginning
    {P : Type}
    (recipient coeternal : P → Prop)
    (noOther : ∀ p, recipient p → ¬ coeternal p) :
    ¬ (∃ p, recipient p ∧ coeternal p) := fun ⟨p,h,c⟩ => noOther p h c

/-- II-II.58.2, arg. 4. The objection supplies the universal application of the proverb and adduces a self-regarding action that needs direction. -/
theorem generalizing_proverbs_statement_about_justice_directing_ones_way_to_every_rectified_operation_includes_self_regarding_acts
    {A : Type}
    (needsDirection selfRegarding directedByJustice : A → Prop)
    (selfCare : A)
    (caseGiven : needsDirection selfCare ∧ selfRegarding selfCare)
    (broadReading : ∀ a, needsDirection a → directedByJustice a) :
    ∃ a, selfRegarding a ∧ directedByJustice a := ⟨selfCare, caseGiven.2, broadReading selfCare caseGiven.1⟩

/-- II-II.58.2, s. c.. The contrary reads the society and fellowship of life described in De officiis as intrinsically interpersonal. -/
theorem ciceros_account_of_justice_as_upholding_fellowship_requires_a_relation_between_persons
    {A : Type}
    (justice sustainsFellowship concernsOthers : A → Prop)
    (deed : A)
    (cicero : ∀ a, justice a → sustainsFellowship a)
    (fellowship : ∀ a, sustainsFellowship a → concernsOthers a)
    (justDeed : justice deed) :
    concernsOthers deed := fellowship deed (cicero deed justDeed)

/-- II-II.58.2, ad 1. Aquinas refers to his earlier treatment of justification. Its denomination from the state attained accounts for calling an interior reordering justice even in a solitary person. -/
theorem justification_takes_its_name_from_the_justice_reached_in_the_person_whose_powers_are_reordered
    {C S : Type}
    (origin destination namedFor : C → S)
    (change : C)
    (injustice justice : S)
    (start : origin change = injustice)
    (arrival : destination change = justice)
    (denomination : ∀ c, namedFor c = destination c) :
    origin change = injustice ∧ namedFor change = justice := Aquinas.MoralJustification.justification_takes_its_name_from_the_terminus_reached origin destination namedFor change injustice justice start arrival denomination

/-- II-II.58.2, ad 2. The reply sends the reader to the preceding answer. Distinct faculties of a single bearer do not supply the distinct persons required for strict justice. -/
theorem the_rule_of_reason_over_appetite_within_one_person_uses_the_analogy_of_justice
    {F P : Type}
    (bearer : F → P)
    (reason appetite : F)
    (person : P)
    (first : bearer reason = person)
    (second : bearer appetite = person) :
    ¬ (bearer reason ≠ bearer appetite) := Aquinas.JusticeAsVirtue.different_parts_of_one_agent_do_not_supply_two_distinct_persons bearer reason appetite person first second

/-- II-II.58.2, ad 3. Aquinas distinguishes God’s eternal will and purpose from its temporal execution toward a created recipient. -/
theorem the_earlier_existence_of_a_purpose_is_compatible_with_the_later_beginning_of_its_effect
    {T : Type}
    (purpose effect : T → Prop)
    (earlier later : T)
    (eternalPurpose : ∀ t, purpose t)
    (createdEffect : ¬ effect earlier ∧ effect later) :
    (purpose earlier ∧ ¬ effect earlier) ∧ (purpose later ∧ effect later) := ⟨⟨eternalPurpose earlier, createdEffect.1⟩, eternalPurpose later, createdEffect.2⟩

/-- II-II.58.2, ad 4. Aquinas adds a second standard when action concerns another person. It must also meet the recipient’s due. -/
theorem rightly_ordered_feeling_alone_can_leave_the_claim_of_a_recipient_unsatisfied
    {A : Type}
    (feelingsOrdered recipientSatisfied fullyRight : A → Prop)
    (deed : A)
    (condition : feelingsOrdered deed ∧ ¬ recipientSatisfied deed)
    (otherPersonsClaim : ∀ a, fullyRight a → recipientSatisfied a) :
    feelingsOrdered deed ∧ ¬ fullyRight deed := ⟨condition.1, fun h => condition.2 (otherPersonsClaim deed h)⟩

end Aquinas.TheHabitOfJusticeAndItsRelationToAnotherDisputed
