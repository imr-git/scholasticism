import Scholasticism.Aquinas.WhatRemainsOfAPowerWhenItsOrganIsLost

namespace Aquinas.Prima

/-- ST I. 78.1, arg. 1 Counting kinds of soul and of power. -/
theorem three_kinds_of_soul_would_limit_the_kinds_of_power_to_three_only_under_a_one_to_one_assignment
    (Person Kind : Type)
    (sense appetite : Person)
    (grade : Person → Kind)
    (shared : grade sense = grade appetite)
    (different : sense ≠ appetite)
    : ¬ (∀ x y, grade x = grade y → x = y) ∧ (∃ p q, grade p = grade q ∧ p ≠ q) := by
  exact ⟨fun all => different (all _ _ shared),⟨sense,appetite,shared,different⟩⟩

/-- ST I. 78.1, arg. 2 Aristotle’s four marks of life. -/
theorem the_four_marks_by_which_something_is_called_living_exclude_appetite_only_if_each_kind_of_power_has_its_own_independent_mark
    (Kind : Type)
    (subject : Kind)
    (senses appetite alive : Kind → Prop)
    (caseSense : senses subject)
    (sign : ∀ x, senses x → alive x)
    (accompaniment : ∀ x, senses x → appetite x)
    : (alive subject ∧ appetite subject) ∧ (∃ x, senses x ∧ appetite x ∧ alive x) := by
  have h := sign _ caseSense
  have k := accompaniment _ caseSense
  exact ⟨⟨h,k⟩,⟨subject,caseSense,k,h⟩⟩

/-- ST I. 78.1, arg. 3 The eye and the green field. -/
theorem a_preference_attributed_to_the_eye_in_sirach_would_exclude_a_special_appetite_only_if_every_preference_were_of_one_kind
    (Person Kind : Type)
    (eye : Person)
    (beauty crop : Kind)
    (pleasant attracts : Person → Kind → Prop)
    (special : Person → Prop)
    (witness : pleasant eye beauty ∧ pleasant eye crop)
    (inclination : ∀ p x, pleasant p x → attracts p x)
    (generalization : ∀ p, (∃ x, attracts p x) → ¬ special p)
    : (attracts eye beauty ∧ attracts eye crop) ∧ ¬ special eye := by
  have h := inclination _ _ witness.1
  have k := inclination _ _ witness.2
  exact ⟨⟨h,k⟩,generalization _ ⟨crop,k⟩⟩

/-- ST I. 78.1, arg. 4 Perception, intellect and appetite as movers. -/
theorem a_desire_that_initiates_motion_excludes_a_further_motor_capacity_only_if_initiation_is_sufficient_for_execution
    (Kind : Type)
    (animal : Kind)
    (perceives desires executes : Kind → Prop)
    (apprehension : perceives animal)
    (inclination : desires animal)
    (sufficient : ∀ x, perceives x → desires x → executes x)
    : executes animal ∧ (∃ x, perceives x ∧ desires x ∧ executes x) := by
  have h := sufficient _ apprehension inclination
  exact ⟨h,⟨animal,apprehension,inclination,h⟩⟩

inductive VitalFamily78 where
  | nutrition | sensation | appetite | locomotion | intellect
  deriving DecidableEq

inductive GradeOfLife78 where
  | plant | fixedAnimal | mobileAnimal | human
  deriving DecidableEq

def vitalFamiliesOfGrade78 : GradeOfLife78 → List VitalFamily78
  | .plant => [.nutrition]
  | .fixedAnimal => [.nutrition, .sensation, .appetite]
  | .mobileAnimal => [.nutrition, .sensation, .appetite, .locomotion]
  | .human => [.nutrition, .sensation, .appetite, .locomotion, .intellect]

/-- ST I. 78.1, s. c. The five named faculties. -/
theorem the_five_families_named_by_aristotle_are_distinct_members_of_the_complete_inventory
    : (vitalFamiliesOfGrade78 .human).length = 5 ∧
      (vitalFamiliesOfGrade78 .human).Nodup ∧
      (∀ f : VitalFamily78, f ∈ vitalFamiliesOfGrade78 .human) := by
  refine ⟨by decide, by decide, ?_⟩
  intro f
  cases f <;> decide

/-- ST I. 78.1, co. Three ways of exceeding the action of bodily nature. -/
theorem three_grades_of_operation_differ_by_use_of_an_organ_and_use_of_a_bodily_quality_as_instrument
    (Kind : Type)
    (nutrition perception thought : Kind)
    (organic usesQuality : Kind → Prop)
    (vegetative : organic nutrition ∧ usesQuality nutrition)
    (sensory : organic perception ∧ ¬ usesQuality perception)
    (intellectual : ¬ organic thought)
    : (nutrition ≠ perception ∧ perception ≠ thought ∧ nutrition ≠ thought) ∧ ¬ (∀ x, organic x → usesQuality x) := by
  exact ⟨⟨fun e => sensory.2 (e ▸ vegetative.2),fun e => intellectual (e ▸ sensory.1),fun e => intellectual (e ▸ vegetative.1)⟩,fun all => sensory.2 (all _ sensory.1)⟩

/-- ST I. 78.1, co. Three ranges of objects. -/
theorem a_sensible_thing_beyond_ones_own_body_and_an_intelligible_thing_beyond_sense_separate_three_ranges
    (Kind : Type)
    (distant intelligibleOnly : Kind)
    (own sensible intelligible : Kind → Prop)
    (ranges : (∀ x, own x → sensible x) ∧ (∀ x, sensible x → intelligible x))
    (outside : sensible distant ∧ ¬ own distant)
    (beyond : intelligible intelligibleOnly ∧ ¬ sensible intelligibleOnly)
    : (¬ (∀ x, sensible x → own x) ∧ ¬ (∀ x, intelligible x → sensible x)) ∧ intelligible distant ∧ distant ≠ intelligibleOnly := by
  exact ⟨⟨fun all => outside.2 (all _ outside.1),fun all => beyond.2 (all _ beyond.1)⟩,ranges.2 _ outside.1,fun e => beyond.2 (e ▸ outside.1)⟩

/-- ST I. 78.1, co. Reception of an object and movement toward it. -/
theorem an_exterior_good_can_be_represented_desired_and_eventually_reached_in_three_distinct_relations
    (Kind : Type)
    (early late : Kind)
    (represented desired reached : Kind → Prop)
    (intention : represented early ∧ desired early ∧ ¬ reached early)
    (arrival : reached late)
    : (represented early ∧ desired early ∧ ¬ reached early) ∧ early ≠ late ∧ ¬ (∀ t, represented t → desired t → reached t) := by
  exact ⟨intention,fun e => intention.2.2 (e ▸ arrival),fun all => intention.2.2 (all _ intention.1 intention.2.1)⟩

/-- ST I. 78.1, co. Four ways of living with five kinds of capacity. -/
theorem the_four_grades_yield_one_three_four_and_five_families_while_sensation_and_appetite_enter_together
    : [GradeOfLife78.plant, .fixedAnimal, .mobileAnimal, .human].map (fun g => (vitalFamiliesOfGrade78 g).length) = [1,3,4,5] ∧
      (∀ g, VitalFamily78.appetite ∈ vitalFamiliesOfGrade78 g ↔ VitalFamily78.sensation ∈ vitalFamiliesOfGrade78 g) ∧
      (VitalFamily78.sensation ∈ vitalFamiliesOfGrade78 .fixedAnimal ∧ VitalFamily78.locomotion ∉ vitalFamiliesOfGrade78 .fixedAnimal) := by
  refine ⟨by decide, ?_, by decide⟩
  intro g
  cases g <;> decide

/-- ST I. 78.1, ad 3 The image of food and the food itself. -/
theorem the_eyes_inclination_to_its_act_of_seeing_and_the_animals_desire_for_the_thing_seen_can_have_different_termini
    (Kind : Type)
    (food likeness : Kind)
    (permitsSight satisfiesWant : Kind → Prop)
    (image : permitsSight likeness ∧ ¬ satisfiesWant likeness)
    (realGood : satisfiesWant food)
    : (permitsSight likeness ∧ ¬ satisfiesWant likeness) ∧ food ≠ likeness ∧ ¬ (∀ x, permitsSight x → satisfiesWant x) := by
  exact ⟨image,fun e => image.2 (e ▸ realGood),fun all => image.2 (all _ image.1)⟩

/-- ST I. 78.1, ad 4 Command and execution. -/
theorem a_fixed_animal_has_appetite_and_sense_without_the_bodily_ability_to_execute_locomotion
    (Kind : Type)
    (fixed : Kind)
    (senses desires locomotive : Kind → Prop)
    (shell : senses fixed)
    (inclination : ∀ x, senses x → desires x)
    (stays : ¬ locomotive fixed)
    : (senses fixed ∧ desires fixed ∧ ¬ locomotive fixed) ∧ ¬ (∀ x, senses x → desires x → locomotive x) := by
  have h := appetite_adds_a_faculty_without_an_extra_grade_of_sensitive_life Kind senses desires locomotive fixed shell inclination stays
  have k := (h.1 _ shell).2
  exact ⟨⟨shell,k,stays⟩,fun all => stays (all _ shell k)⟩

end Aquinas.Prima
