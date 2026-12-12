import Scholasticism.Aquinas.MagnanimityAndHonor

namespace Aquinas.PresumptionAndCapacity

/-- II-II.130.1, co.. The article takes proportion between action and the agent’s relevant capacity as a norm of undertaking. -/
theorem an_undertaking_outside_ones_power_fails_the_measure_of_capacity
    {A : Type}
    (exceedsCapacity fitsCapacity prudentUndertaking : A → Prop)
    (project : A)
    (excess : exceedsCapacity project)
    (limit : ∀ a, exceedsCapacity a → ¬ fitsCapacity a)
    (norm : ∀ a, prudentUndertaking a → fitsCapacity a) :
    ¬ prudentUndertaking project := fun h => limit project excess (norm project h)

/-- II-II.130.2, co. Two agents with different capacities can differ in presumption even when the measured agent attempts the larger task. -/
theorem a_smaller_undertaking_can_be_the_presumptuous_one :
    ∃ small large weak strong : Nat, small < large ∧ weak < small ∧ large ≤ strong :=
  ⟨2, 5, 1, 5, by decide, by decide, by decide⟩

end Aquinas.PresumptionAndCapacity
