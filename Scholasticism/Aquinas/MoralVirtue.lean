import Scholasticism.Aquinas.MoralHabitDistinctions

namespace Aquinas.MoralVirtue

/-- I-II.55.1. A rational power admits many acts and receives its stable determination toward its proper act by habit. -/
theorem human_virtue_perfects_rational_power_by_habit
    {H P : Type}
    (virtue : H → Prop)
    (perfects : H → P → Prop)
    (rational : P → Prop)
    (habitual : H → Prop)
    (v : H)
    (human : virtue v)
    (faculty : ∀ x, virtue x → ∃ p, rational p ∧ perfects x p)
    (determination : ∀ x p, rational p → perfects x p → habitual x) :
    habitual v := by
  obtain ⟨p, reason, h⟩ := faculty v human
  exact determination v p reason h

/-- I-II.55.2. The distinctive rational faculty perfects the human being in action and so its virtue is an operative disposition. -/
theorem human_virtue_is_operative
    {H P : Type}
    (facultyOf : H → P)
    (rational operativePower : P → Prop)
    (operativeHabit : H → Prop)
    (v : H)
    (specific : rational (facultyOf v))
    (form : ∀ p, rational p → operativePower p)
    (perfection : ∀ h, operativePower (facultyOf h) → operativeHabit h) :
    operativeHabit v := perfection v (form (facultyOf v) specific)

/-- I-II.55.3. Evil entails a deficiency whereas virtue perfects the power to its fullest exercise. -/
theorem evil_cannot_be_the_perfection_of_power
    {A : Type}
    (full deficient evil : A → Prop)
    (act : A)
    (perfection : full act)
    (integrity : ∀ x, full x → ¬ deficient x)
    (privation : ∀ x, evil x → deficient x) :
    ¬ evil act := fun h => integrity act perfection (privation act h)

/-- I-II.55.4. The common description of good operative habit can apply to both acquired and infused dispositions, while the origin clause distinguishes them. -/
theorem infusion_clause_distinguishes_definition
    {H : Type}
    (acquired infused goodOperative producedByGodWithoutPractice : H → Prop)
    (a i : H)
    (formation : acquired a)
    (gift : infused i)
    (first : ∀ x, acquired x → goodOperative x ∧ ¬ producedByGodWithoutPractice x)
    (second : ∀ x, infused x → goodOperative x ∧ producedByGodWithoutPractice x) :
    goodOperative a ∧ goodOperative i ∧ a ≠ i := ⟨(first a formation).1, (second i gift).1, fun eq => (first a formation).2 (eq ▸ (second i gift).2)⟩

end Aquinas.MoralVirtue
