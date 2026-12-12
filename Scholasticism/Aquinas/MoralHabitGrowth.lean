import Scholasticism.Aquinas.MoralHabitCauses

namespace Aquinas.MoralHabitGrowth

/-- A model of scientific habit distinguishing its extension over
conclusions from the facility with which a subject can consider them. -/
structure Mastery (Claim : Type) where
  knows : Claim → Prop
  readiness : Nat

/-- I-II.52.1. Two subjects can participate differently in the same range
of knowledge. Numerical readiness records the ordering only. -/
theorem same_extension_different_readiness {Claim : Type} (content : Claim → Prop) (n : Nat) :
    ∃ x y : Mastery Claim, x.knows = content ∧ y.knows = content ∧ x.readiness = n ∧ x.readiness < y.readiness := by
  exact ⟨⟨content, n⟩, ⟨content, n+1⟩, rfl, rfl, rfl, Nat.lt_succ_self n⟩

/-- I-II.52.2. Learning a further geometrical conclusion extends the same
science even if facility is held fixed. -/
theorem enlargement_by_new_conclusion {Claim : Type} (before : Mastery Claim)
    (newClaim : Claim) (novel : ¬ before.knows newClaim) :
    ∃ after : Mastery Claim,
      (∀ p, before.knows p → after.knows p) ∧ after.knows newClaim ∧
      ¬ before.knows newClaim ∧ before.readiness = after.readiness := by
  exact ⟨⟨fun p => before.knows p ∨ p = newClaim, before.readiness⟩,
    fun _ h => Or.inl h, Or.inr rfl, novel, rfl⟩

/-- I-II.52.3. An act of lower intensity does not dispose the habit to growth merely through being of the same kind. -/
theorem exercise_can_fall_short_of_the_habit
    {A : Type}
    (sameKind deficient preparesGrowth : A → Prop)
    (a : A)
    (exercise : sameKind a)
    (intensity : deficient a)
    (disposition : ∀ x, deficient x → ¬ preparesGrowth x) :
    ¬ (∀ x, sameKind x → preparesGrowth x) := fun h => disposition a intensity (h a exercise)

end Aquinas.MoralHabitGrowth
