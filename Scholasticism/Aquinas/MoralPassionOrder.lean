import Scholasticism.Aquinas.MoralMeasuredPassion

namespace Aquinas.MoralPassionOrder

open Aquinas.MoralPassions

/-- The stages are ordered according to generation or acquisition of the
end. This ranking does not order every particular episode in time. -/
def stage : Passion → Nat
  | .love | .hatred => 0
  | .desire | .aversion => 1
  | .hope | .despair => 2
  | .fear | .daring => 3
  | .anger => 4
  | .joy | .sorrow => 5

/-- I-II.25.1. The arduous pursuit by hope falls between the simple desire
for the good and the repose of its possession. -/
theorem hope_between_desire_and_joy :
    stage .desire < stage .hope ∧ stage .hope < stage .joy := by decide

/-- I-II.25.2. Aptitude for the good precedes movement, which precedes
possession in the order of attainment. -/
theorem love_desire_enjoyment : stage .love < stage .desire ∧ stage .desire < stage .joy := by decide

/-- I-II.25.3. Anger arises from an injury already received. All the other
irascible passions concern a good or evil yet to be met. -/
theorem anger_last_among_irascibles (p : Passion) (h : faculty p = .irascible) :
    p = .anger ∨ stage p < stage .anger := by
  cases p <;> simp [faculty] at h <;> decide

inductive Valence where | good | evil
inductive Presence where | present | future

def principal : Valence → Presence → Passion
  | .good, .present => .joy
  | .evil, .present => .sorrow
  | .good, .future => .hope
  | .evil, .future => .fear

/-- I-II.25.4. The two distinctions give four principal passions, each
occupying a distinct case. -/
theorem principal_four (p : Passion) :
    (∃ v t, principal v t = p) ↔ p = .joy ∨ p = .sorrow ∨ p = .hope ∨ p = .fear := by
  constructor
  · intro h
    obtain ⟨v, t, rfl⟩ := h
    cases v <;> cases t <;> decide
  · intro h
    cases h with
    | inl eq => exact ⟨.good, .present, eq.symm⟩
    | inr h =>
      cases h with
      | inl eq => exact ⟨.evil, .present, eq.symm⟩
      | inr h =>
        cases h with
        | inl eq => exact ⟨.good, .future, eq.symm⟩
        | inr eq => exact ⟨.evil, .future, eq.symm⟩

end Aquinas.MoralPassionOrder
