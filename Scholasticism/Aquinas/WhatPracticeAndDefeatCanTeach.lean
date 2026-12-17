import Scholasticism.Aquinas.MoralHope

namespace Aquinas.WhatPracticeAndDefeatCanTeach

/-- Under the same general description of experience, practice can confer
a power while an adverse result corrects an estimate about power. -/
theorem practice_and_a_disappointing_trial_have_different_effects_in_different_subjects
    {P : Type} (trained failed able estimates hopes : P → Prop) (veteran learner : P)
    (practice : trained veteran) (skill : ∀ p, trained p → able p)
    (setback : failed learner) (correction : ∀ p, failed p → ¬ estimates p)
    (appraisal : ∀ p, hopes p → estimates p) (confidence : hopes veteran) :
    (able veteran ∧ estimates veteran) ∧ ¬ hopes learner ∧ veteran ≠ learner := by
  have result := MoralHope.experience_changes_hope_in_two_ways trained failed able estimates hopes
    veteran learner practice skill setback correction appraisal
  exact ⟨⟨result.1,appraisal veteran confidence⟩,result.2,fun eq => result.2 (eq ▸ confidence)⟩

/-- A practice session can extend the range of acts within one's power.
Learning that one already has the power can instead change the estimate
without making the task easier. -/
theorem training_and_instruction_can_both_open_a_prospect_through_different_changes
    (before after : Nat) (increased : before < after) :
    let withinPower := fun s : Nat × Nat => after ≤ s.1
    let expected := fun s : Nat × Nat => after ≤ s.2
    (¬ withinPower (before,before) ∧ withinPower (after,after)) ∧
    (withinPower (after,before) ∧ ¬ expected (after,before)) ∧
    (withinPower (after,after) ∧ expected (after,after)) := by
  have below := Nat.not_le_of_gt increased
  exact ⟨⟨below,Nat.le_refl _⟩,⟨Nat.le_refl _,below⟩,⟨Nat.le_refl _,Nat.le_refl _⟩⟩

/-- Knowing and acting are different perfections. A demonstration can
give a reason to expect an otherwise difficult result before execution. -/
theorem seeing_how_a_task_is_possible_can_affect_the_appetite_before_the_task_is_executed
    {G : Type} (task : G) (shown judges arduous hopes done : G → Prop)
    (lesson : shown task) (challenge : arduous task) (stillFuture : ¬ done task)
    (instruction : ∀ g, shown g → judges g) (stirred : ∀ g, arduous g → judges g → hopes g) :
    (judges task ∧ hopes task ∧ ¬ done task) ∧ ¬ (∀ g, hopes g → done g) := by
  have sees := instruction task lesson
  have expects := stirred task challenge sees
  exact ⟨⟨sees,expects,stillFuture⟩,fun all => stillFuture (all task expects)⟩

/-- The older person's dispiriting experience works by correcting the
estimate. One encounter can reverse it while the underlying limit persists. -/
theorem an_encounter_can_disclose_a_limit_which_was_there_before_the_encounter
    {T : Type} (before after : T) (able expects hopes : T → Prop)
    (weakBefore : ¬ able before) (weakAfter : ¬ able after) (earlier : hopes before)
    (lesson : ¬ expects after) (object : ∀ t, hopes t → expects t) :
    (expects before ∧ ¬ able before) ∧ (¬ hopes after ∧ ¬ able after) ∧ before ≠ after := by
  have first := object before earlier
  exact ⟨⟨first,weakBefore⟩,⟨fun h => lesson (object after h),weakAfter⟩,fun eq => lesson (eq ▸ first)⟩

/-- The third reply makes ignorance a cause by removing a check on an
estimate. Knowing the true limit would exclude the present confidence.
Mere ignorance does not force everyone who lacks the knowledge to hope. -/
theorem ignorance_can_remove_a_check_without_being_a_sufficient_cause_of_hope
    {P : Type} (rash indifferent : P) (knowsLimit estimates hopes : P → Prop)
    (check : ∀ p, knowsLimit p → ¬ estimates p) (hope : ∀ p, hopes p → estimates p)
    (rashness : hopes rash) (unaware : ¬ knowsLimit indifferent) (noInterest : ¬ hopes indifferent) :
    (hopes rash ∧ ¬ knowsLimit rash) ∧ ¬ (∀ p, ¬ knowsLimit p → hopes p) := by
  exact ⟨⟨rashness,fun h => check rash h (hope rash rashness)⟩,fun all => noInterest (all indifferent unaware)⟩

/-- Confidence about what one has learned is compatible with a reversal
in the next contest. Aristotle distinguishes past success from bravery. -/
theorem former_victories_can_ground_confidence_without_settling_the_next_result
    {C : Type} (former next : C) (won expects actsBravely : C → Prop)
    (record : won former) (confidence : expects next) (reversal : ¬ won next) (motive : ¬ actsBravely next) :
    former ≠ next ∧ (expects next ∧ ¬ won next) ∧ ¬ (∀ c, expects c → actsBravely c) := by
  exact ⟨fun eq => reversal (eq ▸ record),⟨confidence,reversal⟩,fun all => motive (all next confidence)⟩

end Aquinas.WhatPracticeAndDefeatCanTeach
