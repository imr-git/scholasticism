import Scholasticism.Aquinas.FailuresOfPersistence

namespace Aquinas.GiftOfFortitude

/-- II-II.139.1, co.. Aquinas attributes the confidence of being led to eternal life to the Spirit’s motion beyond naturally available firmness. -/
theorem the_gift_of_fortitude_adds_confidence_in_the_ultimate_end
    {P : Type}
    (movedTowardEternalLife trustsUltimateHelp freeOfContraryFear : P → Prop)
    (person : P)
    (motion : movedTowardEternalLife person)
    (assurance : ∀ p, movedTowardEternalLife p → trustsUltimateHelp p)
    (firmness : ∀ p, trustsUltimateHelp p → freeOfContraryFear p) :
    freeOfContraryFear person := firmness person (assurance person motion)

/-- II-II.139.2, co.. Aquinas joins Augustine’s numerical association of the fourth gift and beatitude to an association through the intensity of desire. -/
theorem hungering_for_justice_exemplifies_the_arduousness_associated_with_fortitude
    {A : Type}
    (hungersForJustice desiresRightWorkIntensely arduous : A → Prop)
    (disposition : A)
    (image : hungersForJustice disposition)
    (meaning : ∀ a, hungersForJustice a → desiresRightWorkIntensely a)
    (difficulty : ∀ a, desiresRightWorkIntensely a → arduous a) :
    arduous disposition := difficulty disposition (meaning disposition image)

end Aquinas.GiftOfFortitude
