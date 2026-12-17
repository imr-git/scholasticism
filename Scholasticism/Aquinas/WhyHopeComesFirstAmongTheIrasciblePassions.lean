import Scholasticism.Aquinas.MoralPassionOrder

namespace Aquinas.WhyHopeComesFirstAmongTheIrasciblePassions

open Aquinas.MoralPassions Aquinas.MoralPassionOrder

/-- I-II.25.3 co. The ordered pairs in Aquinas's closing sentence
refine the six stages by the precedence of each member within its pair. -/
def withinPair : Passion → Nat
  | .hatred | .aversion | .despair | .daring | .sorrow => 1
  | _ => 0

def orderOfGeneration (p : Passion) : Nat := 2 * stage p + withinPair p

theorem hope_precedes_every_other_irascible_passion_and_anger_follows_the_others
    (p : Passion) (irascible : faculty p = .irascible) :
    (p = .hope ∨ orderOfGeneration .hope < orderOfGeneration p) ∧
    (p = .anger ∨ stage p < stage .anger) := by
  refine ⟨?_, anger_last_among_irascibles p irascible⟩
  cases p <;> simp [faculty] at irascible <;> decide

/-- The additional order within all five two-member stages is explicit.
A sequence of six integers alone leaves each such comparison undecided. -/
theorem the_good_and_evil_pairs_refine_the_six_stages_in_the_order_of_generation :
    orderOfGeneration .love < orderOfGeneration .hatred ∧
    orderOfGeneration .desire < orderOfGeneration .aversion ∧
    orderOfGeneration .hope < orderOfGeneration .despair ∧
    orderOfGeneration .fear < orderOfGeneration .daring ∧
    orderOfGeneration .joy < orderOfGeneration .sorrow := by decide

/-- I-II.25.3 arg. 1–2, ad 1–2. Anger can be more manifest and its
task harder. Neither priority of naming nor difficulty is the motive
that explains hope's priority in the stated order of generation. -/
theorem greater_difficulty_and_salience_of_anger_can_coexist_with_priority_of_hope :
    ∃ difficulty salience : Passion → Nat,
      difficulty .hope < difficulty .daring ∧ difficulty .daring < difficulty .anger ∧
      salience .hope < salience .anger ∧ orderOfGeneration .hope < orderOfGeneration .anger := by
  let difficulty : Passion → Nat := fun p => match p with | .anger => 2 | .daring => 1 | _ => 0
  let salience : Passion → Nat := fun p => match p with | .anger => 1 | _ => 0
  exact ⟨difficulty, salience, by decide, by decide, by decide, by decide⟩

/-- I-II.25.3 arg. 3, ad 3. Departure can be first on a path of
execution, though the intended good explains the departure. -/
theorem earlier_departure_on_a_path_is_compatible_with_first_intending_the_destination :
    ∃ intention travel : Bool → Nat, travel false < travel true ∧ intention true < intention false := by
  exact ⟨fun endPoint => if endPoint then 0 else 1, fun endPoint => if endPoint then 1 else 0,
    by decide, by decide⟩

/-- I-II.25.3 co. The pursuit of retaliation presupposes daring on the
source's account, and daring presupposes hope of prevailing. These are
dependencies of the appetite, and do not imply actual victory. -/
theorem anger_directed_at_retribution_can_presuppose_hope_without_assuring_victory
    {Episode : Type} (e : Episode) (retaliatesInDesire dares hopes prevails : Episode → Prop)
    (anger : retaliatesInDesire e) (readiness : ∀ x, retaliatesInDesire x → dares x)
    (prospect : ∀ x, dares x → hopes x) (failure : ¬ prevails e) :
    (dares e ∧ hopes e) ∧ ¬ (∀ x, hopes x → prevails x) := by
  have daring := readiness e anger
  have hope := prospect e daring
  exact ⟨⟨daring, hope⟩, fun all => failure (all e hope)⟩

end Aquinas.WhyHopeComesFirstAmongTheIrasciblePassions
