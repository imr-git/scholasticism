import Scholasticism.Aquinas.CharityAndContention

namespace Aquinas.CharityAndSchism

/-- II-II.39.1, co.. Aquinas reserves the specific fault of schism for a separation directly willed in relation to ecclesial unity. -/
theorem disrupting_unity_as_an_intended_end_differs_from_incidental_disagreement
    {A : Type}
    (disruptsUnity intendsSeparation specificallySchismatic : A → Prop)
    (incident : A)
    (effect : disruptsUnity incident)
    (unintended : ¬ intendsSeparation incident)
    (formalObject : ∀ a, specificallySchismatic a → intendsSeparation a) :
    disruptsUnity incident ∧ ¬ specificallySchismatic incident := ⟨effect, fun h => unintended (formalObject incident h)⟩

/-- II-II.39.2, co.. Additional contempt or danger can reverse a comparison made on formal objects alone. -/
theorem rank_by_kind_does_not_fix_every_comparison_of_particular_faults
    {F : Type}
    (graverInKind graverInCase : F → F → Prop)
    (unbelief division : F)
    (species : graverInKind unbelief division)
    (circumstances : graverInCase division unbelief)
    (asymmetric : ∀ x y, graverInCase x y → ¬ graverInCase y x) :
    ¬ (∀ x y, graverInKind x y → graverInCase x y) := fun h => asymmetric division unbelief circumstances (h unbelief division species)

/-- II-II.39.3, co.. Aquinas distinguishes the sacramental power received in consecration from its proper use and from removable jurisdiction. -/
theorem consecration_can_persist_when_lawful_exercise_is_lost
    {P : Type}
    (consecrated retainsSacramentalPower lawfulExercise : P → Prop)
    (minister : P)
    (ordination : consecrated minister)
    (permanence : ∀ p, consecrated p → retainsSacramentalPower p)
    (exclusion : ¬ lawfulExercise minister) :
    ¬ (∀ p, retainsSacramentalPower p → lawfulExercise p) := fun h => exclusion (h minister (permanence minister ordination))

/-- II-II.39.4, co.. Aquinas reads Wisdom 11 as requiring a correspondence and gives loss of communion as one selected illustration. -/
theorem a_correspondence_argument_about_penalties_requires_a_shared_object
    {F S O : Type}
    (objectOfFault : F → O)
    (objectOfConsequence : S → O)
    (fault : F)
    (separation : S)
    (communion : O)
    (rupture : objectOfFault fault = communion)
    (loss : objectOfConsequence separation = communion) :
    objectOfFault fault = objectOfConsequence separation := rupture.trans loss.symm

end Aquinas.CharityAndSchism
