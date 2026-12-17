import Scholasticism.Aquinas.LossOfOriginalIntegrity

namespace Aquinas.TemptationAndProvidence

/-- II-II.165.1, co.. Aquinas combines providence preserving created natures with the special protection he attributes to innocence. -/
theorem permission_to_be_tried_is_compatible_with_the_ability_to_resist
    {P : Type}
    (exposedToTemptation canResist necessitatedToConsent : P → Prop)
    (person : P)
    (trial : exposedToTemptation person)
    (aid : canResist person)
    (alternative : ∀ p, canResist p → ¬ necessitatedToConsent p) :
    ∃ p, exposedToTemptation p ∧ ¬ necessitatedToConsent p := ⟨person, trial, alternative person aid⟩

/-- II-II.165.2, co.. Aquinas reads the promise of knowledge and the presented fruit in Genesis as addressing distinct human powers. -/
theorem one_trial_can_address_intellect_and_sense_through_different_objects
    {S : Type}
    (addressesIntellect addressesSense : S → Prop)
    (promise fruit : S)
    (knowledge : addressesIntellect promise)
    (appearance : addressesSense fruit)
    (distinct : promise ≠ fruit) :
    ∃ s t, addressesIntellect s ∧ addressesSense t ∧ s ≠ t := ⟨promise, fruit, knowledge, appearance, distinct⟩

end Aquinas.TemptationAndProvidence
