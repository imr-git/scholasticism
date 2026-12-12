import Scholasticism.Aquinas.MoralVoluntary

namespace Aquinas.MoralCircumstances

/-- I-II.7.1. A circumstance affects an act while lying outside its substance. -/
theorem circumstances_as_accidents
    {Act C : Type}
    (circumstance touches essential accident : C → Act → Prop)
    (a : Act)
    (c : C)
    (location : ∀ x y, circumstance x y → touches x y ∧ ¬ essential x y)
    (inherence : ∀ x y, touches x y → ¬ essential x y → accident x y)
    (h : circumstance c a) :
    accident c a := inherence c a (location c a h).1 (location c a h).2

/-- I-II.7.2. Theological judgment of acts according to their end must consider what sets their proportion to that end. -/
theorem circumstances_relevant_to_theology
    {C : Type}
    (determinesProportion affectsEndJudgment relevant : C → Prop)
    (circumstance : C)
    (measure : determinesProportion circumstance)
    (ordered : ∀ x, determinesProportion x → affectsEndJudgment x)
    (theologian : ∀ x, affectsEndJudgment x → relevant x) :
    relevant circumstance := theologian circumstance (ordered circumstance measure)

/-- The Aristotelian division distinguishes the patient or object of an act
from its effect, which Cicero gathers under the question "what?". -/
inductive Circumstance where
  | who | result | whereAt | instruments | why | manner | whenAt | aboutWhat

inductive Bearing where
  | action | cause | effect
  deriving DecidableEq

def bearing : Circumstance → Bearing
  | .whereAt | .manner | .whenAt => .action
  | .who | .instruments | .why | .aboutWhat => .cause
  | .result => .effect

/-- I-II.7.3. Only the question about what was done concerns the effect.
Place, manner, and time qualify the act itself. -/
theorem effect_or_action (c : Circumstance) :
    (bearing c = .effect ↔ c = .result) ∧
    (bearing c = .action ↔ c = .whereAt ∨ c = .manner ∨ c = .whenAt) := by
  cases c <;> simp [bearing]

/-- I-II.7.4. The end moves the will and thus the circumstance bearing on it chiefly qualifies the act as human. -/
theorem priority_of_the_final_circumstance
    {C G : Type}
    (bearsOn : C → G → Prop)
    (movesWill : G → Prop)
    (specifiesHuman : C → Prop)
    (why : C)
    (endGood : G)
    (finality : bearsOn why endGood)
    (motive : movesWill endGood)
    (humanAct : ∀ c g, bearsOn c g → movesWill g → specifiesHuman c) :
    specifiesHuman why := humanAct why endGood finality motive

end Aquinas.MoralCircumstances
