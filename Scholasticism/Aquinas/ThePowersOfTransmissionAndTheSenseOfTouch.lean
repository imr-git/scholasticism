import Scholasticism.Aquinas.TheWillAsMoverAndIntellectAsProposerOfAnObject

namespace Aquinas.ThePowersOfTransmissionAndTheSenseOfTouch

/-- I-II.83.4, arg. 1. The objector takes first liability among powers as sufficient to establish which is most appropriately described by the word infection. -/
theorem priority_of_will_for_actual_fault_extends_to_the_powers_called_infected_only_if_every_such_priority_uses_the_same_relation
    {P : Type}
    (will : P)
    (firstForAction mostForTransmission : P → Prop)
    (agency : firstForAction will)
    (identification : ∀ p, firstForAction p → mostForTransmission p) :
    mostForTransmission will := identification _ agency

/-- I-II.83.4, ad 1. The reply explicitly restricts each claim to the respect at issue. It distinguishes the will’s remote role from the more immediate action of the other powers. -/
theorem will_can_take_precedence_for_personal_action_while_a_different_power_is_more_immediately_involved_in_transmission
    {P : Type}
    (will organ : P)
    (firstForAction remoteForTransmission closeForTransmission : P → Prop)
    (willCase : firstForAction will ∧ remoteForTransmission will)
    (organCase : closeForTransmission organ)
    (distinction : ∀ p, remoteForTransmission p → ¬ closeForTransmission p) :
    (firstForAction will ∧ closeForTransmission organ) ∧ ¬ (∀ p, firstForAction p → closeForTransmission p) := ⟨⟨willCase.1,organCase⟩,fun all => distinction _ willCase.2 (all _ willCase.1)⟩

/-- I-II.83.4, arg. 2. Aristotle’s division of the soul in Ethics I.13 is used to exclude the generative power. The objection assumes that obedience to the individual’s reason is required in every use of the term. -/
theorem the_inability_of_a_vegetative_power_to_obey_reason_excludes_infection_only_under_a_rule_pertaining_to_personal_culpable_exercise
    {P : Type}
    (generative : P)
    (obeysReason infected : P → Prop)
    (vegetative : ¬ obeysReason generative)
    (generalization : ∀ p, infected p → obeysReason p) :
    ¬ infected generative := fun h => vegetative (generalization _ h)

/-- I-II.83.4, ad 2. The answer distinguishes the will of the person committing a personal fault from the source of the inherited condition in the recipient’s nature. -/
theorem a_power_serving_generation_can_have_a_role_in_transmission_even_if_it_cannot_be_commanded_in_the_way_required_for_an_actual_personal_fault
    {P : Type}
    (power : P)
    (servesOrigin obeysOwnWill transmissive actualSubject : P → Prop)
    (function : servesOrigin power)
    (autonomous : ¬ obeysOwnWill power)
    (role : ∀ p, servesOrigin p → transmissive p)
    (personal : ∀ p, actualSubject p → obeysOwnWill p) :
    (transmissive power ∧ ¬ actualSubject power) ∧ ¬ (∀ p, transmissive p → actualSubject p) := by
  have t := role _ function
  have n := fun h => autonomous (personal _ h)
  exact ⟨⟨t,n⟩,fun all => n (all _ t)⟩

/-- I-II.83.4, arg. 3. The objector draws on Metaphysics I.1, which puts sight ahead in discrimination. It supposes the same rank obtains for the involvement of the senses in transmission. -/
theorem sights_ability_to_reveal_more_differences_assigns_it_priority_only_if_the_inquiry_uses_the_cognitive_measure
    {P : Type}
    (sight touch : P)
    (distinguishesMore closerReason implicatedMore : P → P → Prop)
    (aristotle : distinguishesMore sight touch)
    (cognition : ∀ p q, distinguishesMore p q → closerReason p q)
    (switch : ∀ p q, closerReason p q → implicatedMore p q) :
    implicatedMore sight touch := switch _ _ (cognition _ _ aristotle)

/-- I-II.83.4, ad 3. Aquinas grants the presence of a visual object while assigning to touch the completion of the sensible pleasure relevant to his argument. -/
theorem a_seen_appearance_can_dispose_remotely_toward_a_pleasure_whose_immediate_completion_is_assigned_to_touch
    {S : Type}
    (sight touch : S)
    (presents completes remote : S → Prop)
    (image : presents sight)
    (terminal : completes touch)
    (preparation : remote sight)
    (scope : ∀ s, remote s → ¬ completes s) :
    (presents sight ∧ completes touch ∧ sight ≠ touch) ∧ ¬ (∀ s, presents s → completes s) := by
  have n := scope _ preparation
  exact ⟨⟨image,terminal,fun e => n (e ▸ terminal)⟩,fun all => n (all _ image)⟩

/-- I-II.83.4, s. c.. Augustine distinguishes an organ’s movement, the will’s resistance, and the further actions by which a chosen response might be completed. Aquinas cites the appearance of the inherited condition in the uncommanded movement. -/
theorem the_unbidden_response_described_by_augustine_is_a_witness_to_incomplete_governance_and_does_not_itself_establish_personal_consent
    {P : Type}
    (person : P)
    (feels resists consents fullyGoverned : P → Prop)
    (response : feels person)
    (refusal : resists person)
    (opposition : ∀ p, resists p → ¬ consents p)
    (witness : ∀ p, feels p → resists p → ¬ fullyGoverned p) :
    (feels person ∧ ¬ consents person ∧ ¬ fullyGoverned person) ∧ ¬ (∀ p, feels p → consents p) := by
  have n := opposition _ refusal
  exact ⟨⟨response,n,witness _ response refusal⟩,fun all => n (all _ response)⟩

/-- I-II.83.4, co.. Aquinas explains the use of the term by what can be passed onward. He distinguishes a power’s end in generation, appetitive pleasure, and the sense in which the pleasure is completed. -/
theorem the_generating_power_the_appetite_and_touch_fall_under_a_common_description_through_three_different_roles_in_the_same_act
    {P : Type}
    (generative appetite touch : P)
    (participates transmits named : P → Prop)
    (functions : participates generative ∧ participates appetite ∧ participates touch)
    (communication : ∀ p, participates p → transmits p)
    (usage : ∀ p, transmits p → named p) :
    named generative ∧ named appetite ∧ named touch := by
  have name := fun p h => Aquinas.MoralOriginalSubject.transmissive_language_specially_designates_powers_of_generation participates transmits named p h communication usage
  exact ⟨name _ functions.1,name _ functions.2.1,name _ functions.2.2⟩

end Aquinas.ThePowersOfTransmissionAndTheSenseOfTouch
