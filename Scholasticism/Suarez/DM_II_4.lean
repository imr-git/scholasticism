import Scholasticism.Suarez.DM_I_1

/-! Suárez, Disputationes metaphysicae II.4 §§3–5, 9, 11–12. -/

namespace Suarez

/-- Suárez uses the noun for the capacity to exist (§5) and the participle for
    actual existence (§4). Whatever exists satisfies the first condition (§9). -/
structure SensesOfBeing (Topic : Type u) where
  hasRealEssence : Topic → Prop
  actuallyExists : Topic → Prop
  actual_has_essence : ∀ x, actuallyExists x → hasRealEssence x

variable {Topic : Type u} (b : SensesOfBeing Topic)

@[simp] abbrev SensesOfBeing.canExist := b.hasRealEssence

def SensesOfBeing.potentialOnly (x : Topic) : Prop :=
  b.canExist x ∧ ¬ b.actuallyExists x

@[simp] abbrev SensesOfBeing.merelyPossible := b.potentialOnly

theorem actual_or_potential (x : Topic) :
    b.canExist x ↔ b.actuallyExists x ∨ b.merelyPossible x := by
  constructor
  · intro essence
    by_cases actual : b.actuallyExists x
    · exact Or.inl actual
    · exact Or.inr ⟨essence, actual⟩
  · intro h
    exact h.elim (b.actual_has_essence x) And.left

theorem actual_excludes_potential (x : Topic) (actual : b.actuallyExists x) :
    ¬ b.merelyPossible x :=
  fun potential => potential.2 actual

/-- Reading I.1 §26 with II.4 §3. If a merely possible thing falls in scope, restricting
    the subject matter to actual things excludes a legitimate topic. -/
theorem actual_existence_too_narrow (direct : Topic → Prop)
    (scope : Adequate direct b.canExist) {x : Topic}
    (potential : b.merelyPossible x) : ¬ Adequate direct b.actuallyExists := by
  intro h
  have inScope := (scope x).mp potential.1
  exact potential.2 ((h x).mpr inScope)

end Suarez
