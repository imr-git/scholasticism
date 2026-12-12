import Scholasticism.Aquinas.MoralHabitGrowth
import Scholasticism.Aquinas.TheSwallowOneDemonstrationAndTheReturnToAnImage

namespace Aquinas.TheMealTheDropAndTheNegligentAct

/-- The species of an exercise can remain the same below, at, and above the
habitual level. Participation, unlike specific identity, orders all three. -/
theorem three_acts_of_one_kind_can_stand_differently_to_the_same_habit
    {Kind : Type} (k : Kind) (n : Nat) :
    ∃ low equal high : Kind × Nat,
      low.1 = k ∧ equal.1 = k ∧ high.1 = k ∧
      low.2 < n+1 ∧ equal.2 = n+1 ∧ n+1 < high.2 :=
  ⟨(k,n),(k,n+1),(k,n+2),rfl,rfl,rfl,by simp,rfl,by omega⟩

/-- The author permits an act to prepare growth, including when it matched
the habit. The last of several similar contributions can complete a change. -/
theorem the_first_meal_can_prepare_a_growth_which_the_last_completes
    (needed : Nat) (repeated : 1 < needed) :
    (0 < 1 ∧ ¬ needed ≤ 1) ∧
      (∃ before, before < needed ∧ needed ≤ before+1) := by
  obtain ⟨first,below,enough⟩ :=
    TheSwallowOneDemonstrationAndTheReturnToAnImage.the_last_of_several_equal_steps_can_complete_a_change_the_first_would_leave_unfinished needed repeated
  exact ⟨⟨by decide,first⟩,⟨needed-1,below,enough⟩⟩

/-- Two different outcomes allowed for proportionate acts, at a fixed
habitual level and with the same degree of exertion in both cases. -/
theorem an_act_equal_to_the_habit_can_prepare_or_complete_depending_on_the_patient
    (habit act : Nat) (matched : act = habit) :
    ∃ first last : Nat, act = habit ∧ first+1 < 2 ∧ last < 2 ∧ 2 ≤ last+1 :=
  ⟨0,1,matched,by decide,by decide,by decide⟩

/-- Same-kind exercise does not imply a disposition to increase. In this
model the deficient exercise is one degree below the habit. -/
theorem the_negligent_act_refutes_growth_from_specific_likeness_alone
    (n : Nat) : ¬ (∀ intensity : Nat, True → n+1 ≤ intensity) := by
  exact MoralHabitGrowth.exercise_can_fall_short_of_the_habit (fun _ : Nat => True)
    (fun x => x < n+1) (fun x => n+1 ≤ x) n trivial (Nat.lt_succ_self n)
    (fun _ h => Nat.not_le_of_lt h)

/-- In the rule for direction of change, falling short is compatible with
an unchanged present degree. The disposition is oriented toward diminution. -/
theorem a_disposition_toward_loss_does_not_measure_an_immediate_loss
    (n : Nat) :
    ∃ act current subsequent : Nat, act < current ∧ subsequent = current ∧ ¬ current ≤ act :=
  ⟨n,n+1,n+1,Nat.lt_succ_self _,rfl,Nat.not_le_of_lt (Nat.lt_succ_self _)⟩

/-- Nonuse, contrary action, and deficient exercise are distinct cases.
The last alone is an actual exercise of this habit below its measure. -/
inductive Conduct where
  | inactive
  | contrary
  | exercise (degree : Nat)
  deriving DecidableEq

theorem choosing_a_deficient_exercise_differs_from_nonuse_and_contrary_action
    (n : Nat) :
    ∃ act : Conduct, act = .exercise n ∧ act ≠ .inactive ∧ act ≠ .contrary ∧ n < n+1 :=
  by
    refine ⟨.exercise n, rfl, ?_, ?_, Nat.lt_succ_self _⟩
    · intro eq; cases eq
    · intro eq; cases eq

/-- A conditional model of the universal rule: an adequate act may cross
the threshold or leave a new disposition below it. A deficient act passes
neither condition. The threshold belongs to the recipient. -/
theorem every_adequate_act_either_advances_the_disposition_or_completes_the_change
    (effort habit reserve needed : Nat) :
    let completes := habit ≤ effort ∧ needed ≤ reserve+1
    let prepares := habit ≤ effort ∧ reserve+1 < needed
    (habit ≤ effort → completes ∨ prepares) ∧
      (effort < habit → ¬ completes ∧ ¬ prepares) := by
  dsimp
  omega

end Aquinas.TheMealTheDropAndTheNegligentAct
