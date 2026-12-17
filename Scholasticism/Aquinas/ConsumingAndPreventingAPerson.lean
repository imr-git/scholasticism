import Scholasticism.Aquinas.AssumableNature

namespace Aquinas.ConsumingAndPreventingAPerson

/-- III.4.2 arg. 3 and ad 3. The decretal attribution belongs to the
objection. Aquinas's reply tests the sense of the verb by comparing two
histories. True in the first argument names union from the beginning.
False and true in the second argument name the earlier and later stages. -/
theorem an_independent_person_in_the_counterfactual_history_need_never_have_existed_in_the_actual_one :
    ∃ own : Bool → Bool → Prop,
      (own false true ∧ ¬ own true true) ∧ ¬ own true false ∧
      ¬ ((own false true ∧ ¬ own true true) → own true false) := by
  obtain ⟨own, withoutOwn, otherwiseOwn, _⟩ :=
    Aquinas.AssumableNature.preventing_subsistence_is_not_destroying_a_person
  have difference := And.intro otherwiseOwn (withoutOwn true)
  exact ⟨own, difference, withoutOwn false, fun claim => withoutOwn false (claim difference)⟩

end Aquinas.ConsumingAndPreventingAPerson
