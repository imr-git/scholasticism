import Scholasticism.Aquinas.PerseveranceAndDuration

namespace Aquinas.FailuresOfPersistence

/-- II-II.138.1, co.. The term under discussion concerns giving way to a comparatively weak impediment, which cannot be inferred merely from yielding. -/
theorem yielding_under_overwhelming_pressure_does_not_establish_excessive_softness
    {A : Type}
    (yields weakPressure defectOfSoftness : A → Prop)
    (caseOfDuress : A)
    (yielding : yields caseOfDuress)
    (overwhelm : ¬ weakPressure caseOfDuress)
    (criterion : ∀ a, defectOfSoftness a → weakPressure a) :
    ¬ (∀ a, yields a → defectOfSoftness a) := fun h => overwhelm (criterion caseOfDuress (h caseOfDuress yielding))

/-- II-II.138.2, co.. Excessive adherence to one’s own judgment and perseverance share continuity but differ in whether reason still warrants it. -/
theorem stubborn_adherence_can_fail_the_measure_even_while_it_continues
    {A : Type}
    (continues warranted virtuousPerseverance : A → Prop)
    (stubborn : A)
    (persistence : continues stubborn)
    (unwarranted : ¬ warranted stubborn)
    (measure : ∀ a, virtuousPerseverance a → warranted a) :
    ∃ a, continues a ∧ ¬ virtuousPerseverance a := ⟨stubborn, persistence, fun h => unwarranted (measure stubborn h)⟩

end Aquinas.FailuresOfPersistence
