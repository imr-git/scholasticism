import Scholasticism.Aquinas.TheDebtAndTheMovementOfAnger
import Scholasticism.Aquinas.MoralVirtueMean

namespace Aquinas.TheRuleInTheMatterAndTheMeasureOfTheDebt

/-- Right reason can determine a measure in action. The fact that an
act of apprehension also belongs to reason does not move that measure
from the appetitive act into the cognitive act. -/
theorem a_rule_can_measure_an_appetitive_act_distinct_from_the_act_of_apprehension
    {A : Type} (appetitive cognitive measuredByReason : A → Prop) (act : A)
    (appetite : appetitive act) (distinct : ∀ x, appetitive x → ¬ cognitive x)
    (standard : measuredByReason act) :
    (appetitive act ∧ measuredByReason act) ∧ ¬ (∀ x, measuredByReason x → cognitive x) :=
  ⟨⟨appetite, standard⟩,fun identify => distinct act appetite (identify act standard)⟩

/-- Justice's objective due supplies the rational measure. In a payment
of a determinate number of units external equality can be recognized
even when the payer's affection favours underpayment. -/
theorem the_payers_pleasure_cannot_substitute_for_the_due_in_a_payment
    (due paid short : Nat) (pleased : Nat → Prop) (equal : paid = due) (less : short < due)
    (reluctant : ¬ pleased paid) (delighted : pleased short) :
    JusticeAndRight.MeetsDue due paid ∧ ¬ JusticeAndRight.MeetsDue due short ∧
    ¬ (∀ amount, pleased amount ↔ JusticeAndRight.MeetsDue due amount) := by
  have tests := TheDebtAndTheMovementOfAnger.exact_payment_and_underpayment_are_measured_even_when_the_payers_feelings_are_reversed
    due paid short pleased equal less reluctant delighted
  exact ⟨tests.1.1, tests.2.1, fun all => tests.1.2 ((all paid).2 tests.1.1)⟩

/-- Distributions provide the objection's other mathematical example.
A fixed ratio with unequal weights can assign unequal shares, while
still being an externally checkable rule. -/
theorem one_proportional_distribution_can_determine_two_unequal_shares
    (unit firstWeight secondWeight : Nat) (positive : 0 < unit) (weights : firstWeight < secondWeight) :
    unit * firstWeight < unit * secondWeight ∧
    ¬ (∃ share, unit * firstWeight = share ∧ unit * secondWeight = share) := by
  have different := Nat.mul_lt_mul_of_pos_left weights positive
  exact ⟨different, fun ⟨_, one, two⟩ => Nat.ne_of_lt different (one.trans two.symm)⟩

/-- An agent-relative standard can be determinate for each agent even
when two agents differ. A common level would force their measures to agree. -/
theorem rationally_determinate_responses_for_two_people_need_not_be_a_single_quantity
    {A M : Type} (due response : A → M) (first second : A)
    (distinct : due first ≠ due second) (fits : ∀ x, response x = due x) :
    (response first = due first ∧ response second = due second) ∧
    response first ≠ response second ∧ ¬ (∃ amount, due first = amount ∧ due second = amount) := by
  have noCommon := MoralVirtueMean.the_person_relative_mean_can_vary due first second distinct
  exact ⟨⟨fits first, fits second⟩,fun eq => distinct ((fits first).symm.trans (eq.trans (fits second))),noCommon⟩

end Aquinas.TheRuleInTheMatterAndTheMeasureOfTheDebt
