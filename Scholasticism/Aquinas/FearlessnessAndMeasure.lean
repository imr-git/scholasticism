import Scholasticism.Aquinas.FearAndChoice

namespace Aquinas.FearlessnessAndMeasure

/-- II-II.126.1, co.. Aquinas traces one form of fearlessness to failure to love a good in its due measure. -/
theorem absence_of_fear_can_reflect_a_defective_appreciation_of_a_good
    {A : Type}
    (disregardsProperGood lacksDueFear virtuousFearlessness : A → Prop)
    (attitude : A)
    (neglect : disregardsProperGood attitude)
    (relation : ∀ a, disregardsProperGood a → lacksDueFear a)
    (measure : ∀ a, virtuousFearlessness a → ¬ lacksDueFear a) :
    ¬ virtuousFearlessness attitude := fun h => measure attitude h (relation attitude neglect)

/-- II-II.126.2, co.. Fortitude’s measure concerns the appropriate objects and circumstances of fear. -/
theorem insufficient_fear_and_excessive_fear_both_fall_outside_fortitude
    {A : Type}
    (tooLittle tooMuch appropriate courageous : A → Prop)
    (act : A)
    (extreme : tooLittle act ∨ tooMuch act)
    (defect : ∀ a, tooLittle a → ¬ appropriate a)
    (excess : ∀ a, tooMuch a → ¬ appropriate a)
    (virtue : ∀ a, courageous a → appropriate a) :
    ¬ courageous act := fun h => extreme.elim (fun k => defect act k (virtue act h)) (fun k => excess act k (virtue act h))

end Aquinas.FearlessnessAndMeasure
