import Scholasticism.Aquinas.MoralHatred

namespace Aquinas.MoralDesire

/-- I-II.30.1. The pleasure sought by concupiscence concerns a good apprehended through a bodily organ. -/
theorem concupiscence_is_sensitive_appetite
    {A G : Type}
    (concupiscence sensitive : A → Prop)
    (seeks : A → G → Prop)
    (sensible : G → Prop)
    (a : A)
    (object : ∀ x, concupiscence x → ∃ g, seeks x g ∧ sensible g)
    (appetite : ∀ x g, seeks x g → sensible g → sensitive x)
    (h : concupiscence a) :
    sensitive a := by
  obtain ⟨g, desired, known⟩ := object a h
  exact appetite a g desired known

/-- I-II.30.2. The difference in an object’s motive power distinguishes desire from delight. -/
theorem absent_good_moves_present_good_quiets
    {P G : Type}
    (desires enjoys present : P → G → Prop)
    (p : P)
    (g : G)
    (movement : ∀ x y, desires x y → ¬ present x y)
    (repose : ∀ x y, enjoys x y → present x y)
    (longing : desires p g) :
    ¬ enjoys p g := fun h => movement p g longing (repose p g h)

/-- I-II.30.3. A human can conceive an additional desirable good beyond what the animal nature requires. -/
theorem appetite_can_exceed_natural_requirements
    {P G : Type}
    (envisages desired required : P → G → Prop)
    (p : P)
    (g : G)
    (appearance : envisages p g)
    (additional : ¬ required p g)
    (desire : ∀ x y, envisages x y → desired x y) :
    ∃ x, desired p x ∧ ¬ required p x := ⟨g, desire p g appearance, additional⟩

/-- I-II.30.4. A recurring need at a fixed finite measure differs from an
acquisitive end that can always demand more than a proposed ceiling. -/
theorem recurrence_and_unbounded_acquisition (ration : Nat)
    (needed sought : Nat → Nat) (finiteNeed : ∀ day, needed day = ration)
    (moreWealth : ∀ ceiling, ceiling < sought ceiling) :
    (∀ day, needed day ≤ ration) ∧ ¬ (∃ bound, ∀ n, sought n ≤ bound) := by
  constructor
  · intro day
    rw [finiteNeed day]
    exact Nat.le_refl _
  · intro h
    obtain ⟨bound, covers⟩ := h
    exact Nat.not_lt_of_ge (covers bound) (moreWealth bound)

end Aquinas.MoralDesire
