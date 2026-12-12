import Scholasticism.Aquinas.MoralVirtueOrigins

namespace Aquinas.MoralVirtueMean

/-- I-II.64.1. The rational measure excludes deficiency and excess.
Amounts here model an ordered matter for virtue, such as repayment. -/
theorem agreement_with_measure (actual due : Nat) :
    actual = due ↔ ¬ actual < due ∧ ¬ due < actual := by
  constructor
  · rintro rfl
    exact ⟨Nat.lt_irrefl _, Nat.lt_irrefl _⟩
  · intro h
    exact Nat.le_antisymm (Nat.le_of_not_lt h.2) (Nat.le_of_not_lt h.1)

/-- I-II.64.2. Where the due response varies with the subject, one fixed response cannot realize both differing measures. -/
theorem the_person_relative_mean_can_vary
    {A M : Type}
    (due : A → M)
    (a b : A)
    (circumstances : due a ≠ due b) :
    ¬ (∃ m, due a = m ∧ due b = m) := by
  rintro ⟨v, ha, hb⟩
  exact circumstances (ha.trans hb.symm)

/-- I-II.64.3. Truth measures judgment by its object while practical judgment in turn measures appetite. -/
theorem the_same_rule_measures_reason_and_appetite_differently
    {D : Type}
    (reality practicalJudgment appetitiveResponse : D)
    (truth : practicalJudgment = reality)
    (conformity : appetitiveResponse = practicalJudgment) :
    appetitiveResponse = reality := conformity.trans truth

/-- I-II.64.4. If every human act of charity falls short of the due love of God, none exceeds that measure. -/
theorem the_divine_measure_admits_no_excess_in_love
    {A : Type}
    (actOfCharity fallsShort exceeds : A → Prop)
    (inexhaustible : ∀ a, actOfCharity a → fallsShort a)
    (order : ∀ a, fallsShort a → ¬ exceeds a) :
    ¬ (∃ a, actOfCharity a ∧ exceeds a) := by
  rintro ⟨a, h, excess⟩
  exact order a (inexhaustible a h) excess

end Aquinas.MoralVirtueMean
