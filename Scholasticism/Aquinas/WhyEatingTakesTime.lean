import Scholasticism.Aquinas.TheTimeOfEnjoymentAndItsPossession

namespace Aquinas.WhyEatingTakesTime

/-- I–II.31.5 co., read with I–II.31.2 and Cajetan on article 5,
Leonine VI p. 220. The amount consumed can increase while delight as
achieved at either stage lacks an intrinsically successive part. -/
theorem successive_portions_of_a_meal_can_be_enjoyed_completely_at_each_stage
    (amount : Bool → Nat) (atTerm successive intrinsic varying temporal : Bool → Prop)
    (moreEaten : amount false < amount true)
    (eachPortion : ∀ t, atTerm t) (accompanied : ∀ t, varying t)
    (complete : ∀ t, atTerm t → ¬ successive t)
    (byParts : ∀ t, intrinsic t → successive t)
    (incidental : ∀ t, varying t → temporal t) :
    amount false ≠ amount true ∧ (∀ t, temporal t ∧ ¬ intrinsic t) ∧
      ¬ (∀ t, temporal t → intrinsic t) := by
  have each := fun t => Aquinas.TheTimeOfEnjoymentAndItsPossession.duration_through_a_changing_possession_does_not_make_the_delight_successive_in_its_definition
    t atTerm successive intrinsic varying temporal (eachPortion t) complete byParts
    (accompanied t) incidental
  exact ⟨Nat.ne_of_lt moreEaten, fun t => ⟨(each t).1, (each t).2.1⟩, (each false).2.2⟩

end Aquinas.WhyEatingTakesTime
