import Scholasticism.Aquinas.MagnificenceAndExpense

namespace Aquinas.ScaleAndProportion

/-- II-II.135.1, co. A numerical example isolates the relation to the scale of the work in Aquinas’s account of meanness. -/
theorem the_same_expense_can_be_adequate_for_one_work_and_deficient_for_another :
    ∃ cost smallNeed largeNeed : Nat, smallNeed ≤ cost ∧ cost < largeNeed :=
  ⟨5, 4, 7, by decide, by decide⟩

/-- II-II.135.2, co. A fixed due cost distinguishes spending below it from spending above it. -/
theorem deficient_and_wasteful_expense_are_opposite_relative_to_one_measure (cost due : Nat) :
    cost < due → ¬ due < cost := by omega

end Aquinas.ScaleAndProportion
