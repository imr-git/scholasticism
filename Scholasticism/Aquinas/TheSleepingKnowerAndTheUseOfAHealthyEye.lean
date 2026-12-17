import Scholasticism.Aquinas.MoralHabit
import Scholasticism.Aquinas.ContinenceObedienceTheVowAndTheWholeOfferingDisputed

namespace Aquinas.TheSleepingKnowerAndTheUseOfAHealthyEye

inductive IntellectualState where
  | beforeLearning | possessingAtRest | considering
  deriving DecidableEq

def possesses : IntellectualState → Bool
  | .beforeLearning => false
  | _ => true

def exercises : IntellectualState → Bool
  | .considering => true
  | _ => false

/-- The sleeper and the untrained learner are both currently inactive. The
former possesses the first actuality by which he can consider on awakening. -/
theorem present_inactivity_leaves_open_whether_the_knower_already_possesses_the_science :
    exercises .beforeLearning = exercises .possessingAtRest ∧
    possesses .beforeLearning ≠ possesses .possessingAtRest ∧
    possesses .possessingAtRest = possesses .considering ∧
    exercises .possessingAtRest ≠ exercises .considering := by decide

/-- If operation is the end, the first two links suffice; if an external
product is the end, the same route goes on through operation to the product. -/
theorem orientation_through_nature_reaches_both_the_operation_and_a_product_achieved_by_it
    {G : Type} (ordered : G → G → Prop) (habit nature operation product : G)
    (disposes : ordered habit nature) (endOfNature : ordered nature operation)
    (makes : ordered operation product)
    (compose : ∀ x y z, ordered x y → ordered y z → ordered x z) :
    ordered habit operation ∧ ordered habit product := by
  have toAct := MoralHabit.habit_ordered_to_operation_through_nature ordered habit nature operation disposes endOfNature compose
  exact ⟨toAct, compose habit operation product toAct makes⟩

/-- For a habit inhering in a power, the subject's defining activity explains a
principal orientation. A bodily disposition already ordered to operation through
nature need not have such a power as its subject. -/
theorem all_habits_may_bear_on_operation_while_only_some_do_so_through_a_power_as_subject
    {H : Type} (throughNature inPower principally related : H → Prop) (health science : H)
    (mediated : ∀ h, throughNature h → related h)
    (definitionOfPower : ∀ h, inPower h → principally h)
    (subjectHere : ∀ h, principally h → inPower h)
    (body : throughNature health ∧ ¬ inPower health) (intellect : inPower science) :
    related health ∧ ¬ principally health ∧ principally science ∧ ¬ (∀ h, related h → principally h) := by
  have r := mediated health body.1
  have indirect : ¬ principally health := fun h => body.2 (subjectHere health h)
  exact ⟨r, indirect, definitionOfPower science intellect, fun h => indirect (h health r)⟩

/-- An aptitude can presuppose the faculty in which it inheres while the order
of kinds of quality ranks reference to nature before reference to action. -/
theorem priority_of_the_faculty_as_subject_does_not_reverse_the_priority_of_nature_in_classifying_qualities :
    let facultyFirst : Bool → Nat := fun isHabit => if isHabit then 1 else 0
    let natureFirst : Bool → Nat := fun isHabit => if isHabit then 0 else 1
    facultyFirst false < facultyFirst true ∧ natureFirst true < natureFirst false ∧
    ¬ (∀ a b, facultyFirst a < facultyFirst b → natureFirst a < natureFirst b) := by
  exact ⟨by decide, by decide, fun h => (by decide : ¬ ((1:Nat) < 0)) (h false true (by decide))⟩

/-- In Augustine, Job's trial manifests a prior disposition and Timothy can
follow the advice of 1 Tim 5:23 without losing his ability to abstain. Abraham
also illustrates the distinction in Aquinas's treatment of religious life. -/
theorem the_occasion_that_reveals_a_habit_need_not_be_the_occasion_of_its_acquisition
    {P : Type} (married ready abstains : P → Prop) (abraham : P)
    (marriage : married abraham) (readiness : ready abraham) (conduct : ¬ abstains abraham)
    (patience seen : Bool → Prop) (prior : patience false ∧ ¬ seen false)
    (trial : patience true ∧ seen true) :
    (patience false ∧ patience true ∧ ¬ seen false ∧ seen true) ∧
    ¬ (∀ p, ready p → abstains p) := by
  have augustine := ContinenceObedienceTheVowAndTheWholeOfferingDisputed.abrahams_conjugal_chastity_in_act_is_compatible_with_his_readiness_for_continence
    married ready abstains abraham marriage readiness conduct
  exact ⟨⟨prior.1, trial.1, prior.2, trial.2⟩, augustine.2.2⟩

/-- A power to act when desired, and exercise when appropriate, are both
compatible with present rest. Ability does not entail that every exercise is
called for, or that every wish is appropriate. -/
theorem ability_at_will_and_exercise_at_need_leave_open_times_of_rest :
    let able := fun _ : Bool × Bool => True
    let desired := fun s : Bool × Bool => s.1 = true
    let needed := fun s : Bool × Bool => s.2 = true
    let exercised := fun s : Bool × Bool => s.2 = true
    (∀ s, desired s → able s) ∧ (∀ s, needed s → exercised s) ∧
    (able (false,false) ∧ ¬ desired (false,false) ∧ ¬ exercised (false,false)) ∧
    ¬ (∀ s, desired s → needed s) := by
  exact ⟨fun _ _ => trivial, fun _ h => h, ⟨trivial, by decide, by decide⟩,
    fun h => (by decide : false ≠ true) (h (true,false) rfl)⟩

/-- History of Animals X.1 qualifies its own functional test: an eye may still
see despite a blemish. A successful occurrence is weaker than sound functioning
without pain and with the ability to repeat it. -/
theorem successful_sight_on_one_occasion_does_not_establish_every_condition_of_a_sound_eye
    {E : Type} (sees painless repeatable whollySound : E → Prop) (blemished tired : E)
    (works : sees blemished) (blemish : ¬ whollySound blemished)
    (once : sees tired) (fatigued : ¬ repeatable tired) :
    ¬ (∀ e, sees e → whollySound e) ∧
    ¬ (∀ e, sees e → painless e ∧ repeatable e) := by
  exact ⟨fun h => blemish (h blemished works), fun h => fatigued (h tired once).2⟩

end Aquinas.TheSleepingKnowerAndTheUseOfAHealthyEye
