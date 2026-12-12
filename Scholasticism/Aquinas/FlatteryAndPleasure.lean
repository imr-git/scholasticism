import Scholasticism.Aquinas.AffabilityAndDebt

namespace Aquinas.FlatteryAndPleasure

/-- II-II.115.1, co.. An occasion requiring unwelcome speech for a good end blocks an unconditional rule of pleasing one’s neighbor. -/
theorem invariable_pleasing_can_fail_the_measure_of_affability
    {A : Type}
    (properAffability mustDisplease seeksOnlyPleasure : A → Prop)
    (correction : A)
    (necessity : mustDisplease correction)
    (mean : ∀ a, properAffability a → mustDisplease a → ¬ seeksOnlyPleasure a)
    (pleasing : seeksOnlyPleasure correction) :
    ¬ properAffability correction := fun h => mean correction h necessity pleasing

/-- II-II.115.2, co.. Approval that encourages a neighbor in wrongdoing violates the charity that seeks the neighbor’s good. -/
theorem praise_of_a_wrong_can_harm_the_person_flattered
    {A : Type}
    (praisesWrong confirmsInWrong opposedToCharity : A → Prop)
    (compliment : A)
    (praise : praisesWrong compliment)
    (encouragement : ∀ a, praisesWrong a → confirmsInWrong a)
    (charity : ∀ a, confirmsInWrong a → opposedToCharity a) :
    opposedToCharity compliment := charity compliment (encouragement compliment praise)

end Aquinas.FlatteryAndPleasure
