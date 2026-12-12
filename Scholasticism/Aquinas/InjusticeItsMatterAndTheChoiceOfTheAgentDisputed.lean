import Scholasticism.Aquinas.RenderingADueAndThePriorityOfJusticeDisputed
import Scholasticism.Aquinas.JusticeAndInjustice

namespace Aquinas.InjusticeItsMatterAndTheChoiceOfTheAgentDisputed

/-- II-II.59.1, arg. 1. The objection joins First John 3 on iniquity with a univocal reading of inequality and injustice. -/
theorem identifying_all_inequity_with_particular_injustice_would_apply_particular_injustice_to_every_sin_in_first_john
    {A : Type}
    (sin iniquity particularInjustice : A → Prop)
    (john : ∀ a, sin a → iniquity a)
    (identification : ∀ a, iniquity a → particularInjustice a) :
    ∀ a, sin a → particularInjustice a := fun a h => identification a (john a h)

/-- II-II.59.1, arg. 2. The objection points to the opposition of unjust deeds to other moral virtues and construes it as uniform opposition in the proper object. -/
theorem opposition_to_every_virtue_would_exclude_a_special_vice_if_each_special_vice_were_confined_to_one_opposition
    {V H : Type}
    (special : V → Prop)
    (opposes : V → H → Prop)
    (injustice : V)
    (scope : ∀ h, opposes injustice h)
    (proposedLimit : ∀ v, special v → ∃ h, ¬ opposes v h) :
    ¬ special injustice := fun h => let ⟨v,hv⟩ := proposedLimit injustice h; hv (scope v)

/-- II-II.59.1, arg. 3. Augustine’s assertion that sins are in the will gives universality to the subject. The objector transfers it to the specific vice. -/
theorem the_objection_from_the_will_relies_on_a_common_subject_determining_the_scope_of_a_vice
    {A : Type}
    (sin involvesWill unjust : A → Prop)
    (augustine : ∀ a, sin a → involvesWill a)
    (subjectCriterion : ∀ a, involvesWill a → unjust a) :
    ∀ a, sin a → unjust a := fun a h => subjectCriterion a (augustine a h)

/-- II-II.59.1, s. c.. The contrary infers a special vice by opposition to particular justice. The formal account transfers the virtue’s proper matter to the corresponding contrary. -/
theorem a_vice_opposed_to_a_virtue_in_its_proper_matter_can_be_identified_by_that_same_matter
    {V O : Type}
    (matter : V → O)
    (opposed : V → V → Prop)
    (justice injustice : V)
    (equitableShare : O)
    (specialMatter : matter justice = equitableShare)
    (opposition : opposed injustice justice)
    (sameField : ∀ v w, opposed v w → matter v = matter w) :
    matter injustice = equitableShare := (sameField injustice justice opposition).trans specialMatter

/-- II-II.59.1, ad 1. Aquinas explains the biblical universality through opposition to the divine good, analogous to the common good in legal justice. -/
theorem every_sin_can_be_termed_iniquity_with_respect_to_the_divine_good_without_equating_it_with_a_distributive_inequality
    {A : Type}
    (sin opposesDivineGood termedIniquity : A → Prop)
    (moralPremise : ∀ a, sin a → opposesDivineGood a)
    (scripturalSense : ∀ a, opposesDivineGood a → termedIniquity a) :
    ∀ a, sin a → termedIniquity a := fun a ha => scripturalSense a (moralPremise a ha)

/-- II-II.59.1, ad 2. The two grounds of opposed virtue can diverge in either direction. -/
theorem different_virtues_can_concern_one_outward_deed_under_its_external_term_and_its_inward_origin :
    ¬ (∀ a, Aquinas.PassionExternalOperationAndEqualityDisputed.wrongfulTaking a ↔
      Aquinas.PassionExternalOperationAndEqualityDisputed.acquisitiveDesire a) := by
  intro equivalence
  exact Aquinas.PassionExternalOperationAndEqualityDisputed.acquisitive_desire_and_wrongful_taking_can_each_occur_without_the_other.1
    (fun a => (equivalence a).2)

/-- II-II.59.1, ad 3. Aquinas distinguishes the subject in which a virtue exists from the proper matter in respect of which the virtue perfects that subject. -/
theorem the_scope_of_the_will_can_exceed_the_scope_of_particular_justice_whose_object_is_an_external_relation
    {A : Type}
    (willed interpersonal properMatter : A → Prop)
    (inward : A)
    (interiorChoice : willed inward ∧ ¬ interpersonal inward)
    (boundary : ∀ a, properMatter a → interpersonal a) :
    ∃ a, willed a ∧ ¬ properMatter a := ⟨inward, interiorChoice.1, fun h => interiorChoice.2 (boundary inward h)⟩

/-- II-II.59.2, arg. 1. The objection transfers the rule that habits are specified by objects to every performance whose result belongs materially to the relevant kind. -/
theorem classifying_every_outward_inequality_as_an_act_from_a_habit_would_ascribe_injustice_on_material_evidence_alone
    {A : Type}
    (unequal expressesHabit : A → Prop)
    (deed : A)
    (outcome : unequal deed)
    (conflation : ∀ a, unequal a → expressesHabit a) :
    expressesHabit deed := conflation deed outcome

/-- II-II.59.2, arg. 2. The objector takes Aristotle’s remark about the difficulty of doing injustice to concern every outwardly unjust act. -/
theorem the_objection_from_aristotle_reaches_the_habit_only_if_every_instance_of_doing_the_unjust_counts_as_an_act_from_choice
    {A : Type}
    (outwardlyUnjust chosenForItself habitual : A → Prop)
    (deed : A)
    (result : outwardlyUnjust deed)
    (interpretation : ∀ a, outwardlyUnjust a → chosenForItself a)
    (character : ∀ a, chosenForItself a → habitual a) :
    habitual deed := character deed (interpretation deed result)

/-- II-II.59.2, arg. 3. The objection supposes the inference from action to agent’s character carries over from intemperance to outwardly unjust action without qualification. -/
theorem the_analogy_with_intemperance_requires_the_same_relation_to_the_moral_object_in_both_cases
    {A : Type}
    (materiallyUnjust formallyDisordered revealsHabit : A → Prop)
    (deed : A)
    (result : materiallyUnjust deed)
    (analogy : ∀ a, materiallyUnjust a → formallyDisordered a)
    (comparison : ∀ a, formallyDisordered a → revealsHabit a) :
    revealsHabit deed := comparison deed (analogy deed result)

/-- II-II.59.2, s. c.. The contrary states the nonimplication. The earlier proof from the article exhibits an inadvertent case where the external measure fails without a settled choice. -/
theorem aristotles_case_of_doing_an_unjust_thing_without_an_unjust_habit_is_realized_by_an_unintended_unequal_result
    {A : Type}
    (unequal chosenAsUnjust actsFromUnjustHabit : A → Prop)
    (errorCase : A)
    (result : unequal errorCase)
    (inadvertence : ¬ chosenAsUnjust errorCase)
    (habit : ∀ a, actsFromUnjustHabit a → chosenAsUnjust a) :
    unequal errorCase ∧ ¬ actsFromUnjustHabit errorCase := Aquinas.JusticeAndInjustice.an_unintended_unequal_outcome_can_occur_without_a_settled_unjust_choice unequal chosenAsUnjust actsFromUnjustHabit errorCase result inadvertence habit

/-- II-II.59.2, ad 1. Aquinas distinguishes a merely occurring external result from what the person chooses as the end in the act. -/
theorem an_incidental_material_object_does_not_supply_the_intended_formal_object_that_specifies_a_habit
    {A O : Type}
    (material intended : A → O)
    (deed : A)
    (inequality : O)
    (result : material deed = inequality)
    (indirect : intended deed ≠ inequality) :
    material deed ≠ intended deed := fun h => indirect (h.symm.trans result)

/-- II-II.59.2, ad 2. The reply restricts the Aristotelian remark to choosing the unjust itself as pleasing. An ulterior motive alone cannot supply that condition. -/
theorem finding_injustice_attractive_for_its_own_sake_is_the_mark_of_the_settled_disposition_in_aristotles_example
    {A : Type}
    (chosenForItself actFromHabit : A → Prop)
    (outburst : A)
    (ulteriorMotive : ¬ chosenForItself outburst)
    (character : ∀ a, actFromHabit a → chosenForItself a) :
    ¬ actFromHabit outburst := fun h => ulteriorMotive (character outburst h)

/-- II-II.59.2, ad 3. The external measure of justice permits calling an unintended result materially unequal. The agent-relative measure of temperance supplies no parallel attribution on that basis alone. -/
theorem an_external_imbalance_can_be_identified_without_taking_the_agent_itself_as_the_measure_of_temperance
    {A : Type}
    (outwardInequality accidental meetsCriterionOfTemperance : A → Prop)
    (deed : A)
    (outcome : outwardInequality deed ∧ accidental deed)
    (personalMeasure : ∀ a, meetsCriterionOfTemperance a → ¬ accidental a) :
    outwardInequality deed ∧ ¬ meetsCriterionOfTemperance deed := ⟨outcome.1, fun h => personalMeasure deed h outcome.2⟩

end Aquinas.InjusticeItsMatterAndTheChoiceOfTheAgentDisputed
