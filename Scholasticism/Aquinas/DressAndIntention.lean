import Scholasticism.Aquinas.PlayAndOutwardConduct

namespace Aquinas.DressAndIntention

/-- II-II.169.1, co.. Aquinas follows Augustine in observing that conspicuous neglect of appearance can itself serve a desire to be seen. -/
theorem plain_appearance_alone_does_not_exclude_vainglory
    {A : Type}
    (plainAppearance seeksRecognition freeOfVainglory : A → Prop)
    (display : A)
    (simplicity : plainAppearance display)
    (motive : seeksRecognition display)
    (vanity : ∀ a, seeksRecognition a → ¬ freeOfVainglory a) :
    ¬ (∀ a, plainAppearance a → freeOfVainglory a) := fun h => vanity display motive (h display simplicity)

/-- II-II.169.2, co.. Aquinas’s treatment of dress distinguishes its outward form from the end of pleasing a spouse or enticing another to wrongdoing. -/
theorem desire_to_please_a_spouse_and_an_intention_to_deceive_differ
    {A : Type}
    (outwardAdornment fittingMaritalEnd deceptiveEnd : A → Prop)
    (clothing : A)
    (appearance : outwardAdornment clothing)
    (endOfAct : fittingMaritalEnd clothing)
    (distinction : ¬ deceptiveEnd clothing) :
    ∃ a, outwardAdornment a ∧ fittingMaritalEnd a ∧ ¬ deceptiveEnd a := ⟨clothing, appearance, endOfAct, distinction⟩

end Aquinas.DressAndIntention
