import Scholasticism.Aquinas.MoralPassivity

namespace Aquinas.MoralPassions

inductive Passion where
  | love | hatred | desire | aversion | joy | sorrow
  | hope | despair | fear | daring | anger
  deriving DecidableEq, Repr

inductive Faculty where
  | concupiscible | irascible
  deriving DecidableEq

inductive ObjectAspect where
  | good | evil | arduousGood | arduousEvil
  deriving DecidableEq

def objectOf : Passion → ObjectAspect
  | .love | .desire | .joy => .good
  | .hatred | .aversion | .sorrow => .evil
  | .hope | .despair => .arduousGood
  | .fear | .daring | .anger => .arduousEvil

def faculty : Passion → Faculty
  | .love | .hatred | .desire | .aversion | .joy | .sorrow => .concupiscible
  | .hope | .despair | .fear | .daring | .anger => .irascible

/-- A paired contrast in the division of article 4. For the irascible
pairs it is approach and retreat regarding the same arduous object. -/
def paired : Passion → Option Passion
  | .love => some .hatred
  | .hatred => some .love
  | .desire => some .aversion
  | .aversion => some .desire
  | .joy => some .sorrow
  | .sorrow => some .joy
  | .hope => some .despair
  | .despair => some .hope
  | .fear => some .daring
  | .daring => some .fear
  | .anger => none

/-- I-II.23.1. The arduous aspect separates the genera of passion. -/
theorem irascible_iff_arduous (p : Passion) :
    faculty p = .irascible ↔ objectOf p = .arduousGood ∨ objectOf p = .arduousEvil := by
  cases p <;> decide

/-- I-II.23.2. A concupiscible pair contrasts objects, whereas an
irascible pair can approach or retreat from the same arduous object. -/
theorem paired_objects (p q : Passion) (h : paired p = some q) :
    (faculty p = .concupiscible → objectOf p ≠ objectOf q) ∧
    (faculty p = .irascible → objectOf p = objectOf q) := by
  cases p <;> simp [paired] at h <;> subst q <;> decide

/-- I-II.23.3. Anger concerns an injury already present. The arduous good
already attained supplies no counterpart; it is an object of rest. -/
theorem anger_has_no_paired_contrary (p : Passion) : paired p = none ↔ p = .anger := by
  cases p <;> decide

def concupiscibleKinds : List Passion := [.love, .hatred, .desire, .aversion, .joy, .sorrow]
def irascibleKinds : List Passion := [.hope, .despair, .fear, .daring, .anger]

/-- I-II.23.4. The six and five exhaust the classification. Each of the
two lists has no repeated entry. -/
theorem eleven_kinds :
    concupiscibleKinds.length = 6 ∧ irascibleKinds.length = 5 ∧
    (∀ p : Passion, p ∈ concupiscibleKinds ↔ p ∉ irascibleKinds) ∧
    (∀ p : Passion, p ∈ concupiscibleKinds ∨ p ∈ irascibleKinds) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro p <;> cases p <;> decide

end Aquinas.MoralPassions
