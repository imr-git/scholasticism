import Scholasticism.Aquinas.FearlessnessAndMeasure

namespace Aquinas.DaringAndMeasure

/-- II-II.127.1, co.. Aquinas distinguishes daring as a passion from the excess sometimes denoted by the same word. -/
theorem a_measured_movement_of_daring_need_not_be_rashness
    {A : Type}
    (daring measured rash : A → Prop)
    (response : A)
    (movement : daring response)
    (proportion : measured response)
    (excess : ∀ a, rash a → ¬ measured a) :
    ∃ a, daring a ∧ ¬ rash a := ⟨response, movement, fun h => excess response h proportion⟩

/-- II-II.127.2, co.. The reason for the opposition is that fortitude governs daring precisely under a rational measure. -/
theorem excessive_daring_opposes_the_measure_proper_to_fortitude
    {A : Type}
    (excessiveDaring rightlyModeratesDaring conformsToFortitude : A → Prop)
    (act : A)
    (excess : excessiveDaring act)
    (defect : ∀ a, excessiveDaring a → ¬ rightlyModeratesDaring a)
    (virtue : ∀ a, conformsToFortitude a → rightlyModeratesDaring a) :
    ¬ conformsToFortitude act := fun h => defect act excess (virtue act h)

end Aquinas.DaringAndMeasure
