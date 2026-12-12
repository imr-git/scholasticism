import Scholasticism.Aquinas.Existence
import Scholasticism.Aquinas.MoralHabitCauses
import Scholasticism.Aquinas.TheWillingDebtorAndTheActOfRepayment

namespace Aquinas.TheStoneTheLyrePlayerAndTheMovedMover

/-- Repetition cannot train a stone upward if throwing it leaves its
own natural tendency unchanged. The height reached on any one throw
is not the tendency compared before and after the throw. -/
theorem repeatedly_throwing_a_stone_need_not_change_its_own_direction_of_motion
    {D : Type} (tendency : Nat → D) (down : D) (initial : tendency 0 = down)
    (unchanged : ∀ n, tendency (n + 1) = tendency n) : ∀ n, tendency n = down := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih => exact (unchanged n).trans ih

/-- An act can belong to a single person while the principle guiding it
and the power receptive of its direction are distinct. The prohibition
of self-actualization from I.2.3 concerns the very same respect. -/
theorem distinct_principles_of_one_person_can_move_one_another_without_same_respect_self_actualization
    {P R A : Type} (moves : P → P → R → Prop) (actual potential : P → R → Prop)
    (owner : P → A) (guide recipient : P) (respect : R)
    (inOne : owner guide = owner recipient) (motion : moves guide recipient respect)
    (transition : ∀ p q r, moves p q r → actual p r ∧ potential q r)
    (exclusive : ∀ p r, actual p r → ¬ potential p r) :
    guide ≠ recipient ∧ (∃ p q, owner p = owner q ∧ moves p q respect) ∧
      ¬ moves recipient recipient respect := by
  have same := Prima.no_self_actualization moves actual potential transition exclusive
  exact ⟨fun e => same recipient respect (e ▸ motion), ⟨guide, recipient, inOne, motion⟩,
    same recipient respect⟩

/-- In the moral instance the recipient of guidance is itself active. The
presence of an outgoing action does not cancel the incoming direction.
The qualification in the first reply is essential. -/
theorem an_appetite_can_acquire_a_quality_through_the_direction_under_which_it_acts
    {P : Type} (moves : P → P → Prop) (object appetite member : P) (receives : P → Prop)
    (drawn : moves object appetite) (orders : moves appetite member)
    (affected : ∀ p, (∃ q, moves q p) → receives p) :
    receives appetite ∧ (∃ q, moves appetite q) ∧ ¬ (∀ p, (∃ q, moves p q) → ¬ receives p) := by
  have directions := TheWillingDebtorAndTheActOfRepayment.an_appetite_moved_by_an_object_can_move_something_else_without_being_purely_active
    moves object appetite member drawn orders
  have received := affected appetite directions.1
  exact ⟨received, directions.2.1, fun h => h appetite directions.2.1 received⟩

/-- In I–II.51.2 apprehension and a known principle do different work.
Reason presents a good to appetite, while a principle guides the intellect
in reasoning about conclusions. The recipient of each formed disposition
can be identified without identifying the two intellectual and moral acts. -/
theorem the_direction_of_appetite_and_of_reasoning_can_produce_habits_in_different_powers
    {P : Type} (appetite intellect : P) (distinct : appetite ≠ intellect)
    (moved practiced disposed habit : P → Prop)
    (underReason : moved appetite) (underPrinciples : moved intellect)
    (moralActs : practiced appetite) (inferences : practiced intellect)
    (imprint : ∀ p, moved p → practiced p → disposed p)
    (settles : ∀ p, disposed p → practiced p → habit p) :
    habit appetite ∧ habit intellect ∧ ∃ p q, habit p ∧ habit q ∧ p ≠ q := by
  have moral := MoralHabitCauses.repeated_acts_dispose_the_recipient
    moved practiced disposed habit appetite underReason moralActs imprint settles
  have science := MoralHabitCauses.repeated_acts_dispose_the_recipient
    moved practiced disposed habit intellect underPrinciples inferences imprint settles
  exact ⟨moral, science, ⟨appetite, intellect, moral, science, distinct⟩⟩

/-- A limited model of the good and bad lyre player. Each well-executed or
ill-executed exercise reinforces its corresponding disposition. Aristotle's
example distinguishes practice by its manner, even at equal frequencies. -/
def effectsOfPractice : List Bool → Nat × Nat
  | [] => (0, 0)
  | true :: xs => ((effectsOfPractice xs).1 + 1, (effectsOfPractice xs).2)
  | false :: xs => ((effectsOfPractice xs).1, (effectsOfPractice xs).2 + 1)

theorem equal_numbers_of_well_and_ill_executed_practices_can_form_different_dispositions
    (n : Nat) : effectsOfPractice (List.replicate n true) = (n, 0) ∧
      effectsOfPractice (List.replicate n false) = (0, n) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp [List.replicate_succ, effectsOfPractice, ih.1, ih.2]

/-- The counterauthority in Ethics II concerns virtue and vice. Without
knowing the manner of the repeated acts one cannot infer the resulting
disposition from their number alone. -/
theorem no_rule_using_only_the_count_recovers_the_result_of_every_practice :
    ¬ ∃ byCount : Nat → Nat × Nat, ∀ xs, byCount xs.length = effectsOfPractice xs := by
  rintro ⟨byCount, pattern⟩
  have one := equal_numbers_of_well_and_ill_executed_practices_can_form_different_dispositions 1
  have sound : byCount 1 = (1, 0) := (pattern [true]).trans one.1
  have unsound : byCount 1 = (0, 1) := (pattern [false]).trans one.2
  exact Nat.noConfusion (congrArg Prod.fst (sound.symm.trans unsound))

/-- The objection compares a learner's early performance with the later
habit. The principal source acting through that performance also enters
the comparison. Local ranks model the two comparisons in the third reply;
no global ranking of all causes is assumed. -/
theorem an_imperfect_exercise_can_transmit_the_direction_of_a_principle_superior_to_the_acquired_habit
    {C : Type} (rank : C → Nat) (guides produces : C → C → Prop)
    (principle exercise habit : C) (direction : guides principle exercise) (effect : produces exercise habit)
    (imperfect : rank exercise < rank habit) (superior : rank habit < rank principle) :
    (∃ c, guides c exercise ∧ produces exercise habit ∧ rank habit < rank c) ∧
      ¬ (∀ c, guides c exercise → rank c ≤ rank exercise) := by
  exact ⟨⟨principle, direction, effect, superior⟩,
    fun h => (Nat.not_le_of_lt (Nat.lt_trans imperfect superior)) (h principle direction)⟩

/-- In the parallel Disputed Question on Virtues I.9, the contribution of
reason explains why even a fixed inclination need not be a moral virtue. -/
theorem a_firm_inclination_requires_rational_direction_to_count_as_a_moral_virtue
    {D : Type} (settled chosenByRule moral : D → Prop) (d : D)
    (stable : settled d) (unruled : ¬ chosenByRule d)
    (definition : ∀ x, moral x → chosenByRule x) :
    settled d ∧ ¬ moral d ∧ ¬ (∀ x, settled x → moral x) := by
  have defect : ¬ moral d := fun h => unruled (definition d h)
  exact ⟨stable, defect, fun h => defect (h d stable)⟩

end Aquinas.TheStoneTheLyrePlayerAndTheMovedMover

