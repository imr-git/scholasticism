import Scholasticism.Aquinas.JusticeAndTalebearing

namespace Aquinas.JusticeAndDerision

/-- II-II.75.1, co.. The infliction of shame and the loss of standing in another person’s judgment are distinguishable intended effects. -/
theorem an_intention_to_put_someone_to_shame_distinguishes_derision
    {A E : Type}
    (intendedEffect : A → E)
    (derision detraction : A)
    (shame reputationLoss : E)
    (ridicule : intendedEffect derision = shame)
    (slander : intendedEffect detraction = reputationLoss)
    (effects : shame ≠ reputationLoss) :
    derision ≠ detraction := fun h => effects (ridicule.symm.trans ((congrArg intendedEffect h).trans slander))

/-- II-II.75.2, co.. Aquinas distinguishes laughing about something small from regarding another person as so insignificant that a serious harm is treated as small. -/
theorem making_light_of_a_person_differs_from_noticing_a_small_defect
    {A : Type}
    (defectSmall disregardsPerson : A → Prop)
    (caseInPoint : A)
    (minorMatter : defectSmall caseInPoint)
    (respect : ¬ disregardsPerson caseInPoint) :
    ¬ (∀ a, defectSmall a → disregardsPerson a) := fun h => respect (h caseInPoint minorMatter)

end Aquinas.JusticeAndDerision
