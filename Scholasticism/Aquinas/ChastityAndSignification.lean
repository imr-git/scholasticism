import Scholasticism.Aquinas.IntoxicationAndResponsibility

namespace Aquinas.ChastityAndSignification

/-- II-II.151.1, co.. Aquinas treats the measure of desire according to reason as the immediate ground for placing chastity among virtues. -/
theorem chastity_is_classified_by_its_ordering_of_desire
    {A : Type}
    (measuresDesire preservesReason goodAsVirtuous : A → Prop)
    (act : A)
    (order : measuresDesire act)
    (measure : ∀ a, measuresDesire a → preservesReason a)
    (good : ∀ a, preservesReason a → goodAsVirtuous a) :
    goodAsVirtuous act := good act (measure act order)

/-- II-II.151.2, co.. Aquinas reads 2 Corinthians 11 as applying the language of fidelity to the soul’s attachment to God. -/
theorem the_spiritual_use_of_chastity_extends_beyond_its_proper_bodily_matter
    {A : Type}
    (faithfulAttachment spiritualChastity bodilyMatter : A → Prop)
    (faith : A)
    (devotion : faithfulAttachment faith)
    (analogy : ∀ a, faithfulAttachment a → spiritualChastity a)
    (spiritual : ¬ bodilyMatter faith) :
    ∃ a, spiritualChastity a ∧ ¬ bodilyMatter a := ⟨faith, analogy faith devotion, spiritual⟩

/-- II-II.151.3, co.. Aquinas distinguishes the species of these virtues through the operations to which the pleasures belong, nourishing an individual or generating offspring. -/
theorem different_operations_and_ends_differentiate_chastity_from_abstinence
    {V E : Type}
    (properEnd : V → E)
    (abstinence chastity : V)
    (sustenance generation : E)
    (food : properEnd abstinence = sustenance)
    (sexual : properEnd chastity = generation)
    (distinct : sustenance ≠ generation) :
    abstinence ≠ chastity := fun h => distinct (food.symm.trans ((congrArg properEnd h).trans sexual))

/-- II-II.151.4, co.. Aquinas connects pudicitia to observable signs associated with the proper matter of chastity. -/
theorem reserve_about_outward_signs_can_express_a_circumstance_of_chastity
    {A : Type}
    (outwardSign governedByReserve orderedToChastity : A → Prop)
    (gesture : A)
    (visible : outwardSign gesture)
    (reserve : governedByReserve gesture)
    (relation : ∀ a, outwardSign a → governedByReserve a → orderedToChastity a) :
    orderedToChastity gesture := relation gesture visible reserve

end Aquinas.ChastityAndSignification
