import Scholasticism.Aquinas.CharityAndWisdom

namespace Aquinas.CharityAndFolly

/-- II-II.46.1, co.. Aquinas distinguishes a dulled exercise of judgment about causes from the complete absence of the power. -/
theorem an_impaired_judgment_is_distinguishable_from_no_capacity_to_judge
    {P : Type}
    (hasCapacity dullExercise : P → Prop)
    (agent : P)
    (faculty : hasCapacity agent)
    (impairment : dullExercise agent) :
    ¬ (∀ p, dullExercise p → ¬ hasCapacity p) := fun h => h agent impairment faculty

/-- II-II.46.2, co.. The article distinguishes an involuntary cause of impaired judgment from voluntary absorption in things that impede spiritual judgment. -/
theorem a_natural_impairment_need_not_be_a_voluntary_fault
    {P : Type}
    (impaired voluntary culpable : P → Prop)
    (person : P)
    (nature : impaired person)
    (unchosen : ¬ voluntary person)
    (moralAttribution : ∀ p, culpable p → voluntary p) :
    impaired person ∧ ¬ culpable person := ⟨nature, fun h => unchosen (moralAttribution person h)⟩

/-- II-II.46.3, co.. Aquinas connects intellectual dullness with pleasure’s capture of the attention needed for a particular spiritual judgment. -/
theorem absorption_in_sensible_pleasure_can_displace_attention_to_divine_causes
    {A : Type}
    (absorbed attentionAvailable judgesDivine : A → Prop)
    (episode : A)
    (pleasure : absorbed episode)
    (capture : ∀ a, absorbed a → ¬ attentionAvailable a)
    (condition : ∀ a, judgesDivine a → attentionAvailable a) :
    ¬ judgesDivine episode := FaithIntellectualFaults.preoccupation_can_impede_intellectual_abstraction absorbed attentionAvailable judgesDivine episode pleasure capture condition

end Aquinas.CharityAndFolly
