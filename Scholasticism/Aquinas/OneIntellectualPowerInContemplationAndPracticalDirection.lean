import Scholasticism.Aquinas.IntelligenceAsAnActAndTheSeveralNamesOfTheIntellect

namespace Aquinas.Prima

/-- ST I. 79.11, arg. 1 Two senses of moving. -/
theorem the_inference_from_motion_to_a_separate_faculty_needs_practical_direction_to_count_as_executing_the_motion
    (Person Kind : Type)
    (mind : Person)
    (action : Kind)
    (directs executes : Person → Kind → Prop)
    (apprehends : Person → Kind → Prop)
    (judges : apprehends mind action)
    (practical : directs mind action)
    (movement : ¬ executes mind action)
    : (apprehends mind action ∧ directs mind action ∧ ¬ executes mind action) ∧ ¬ (∀ p k, directs p k → executes p k) := by
  exact ⟨⟨judges,practical,movement⟩,fun all => movement (all _ _ practical)⟩

/-- ST I. 79.11, arg. 2 The true and the good. -/
theorem knowing_and_desiring_a_single_good_can_differ_in_formal_aspect_without_giving_practical_and_speculative_thought_different_formal_objects
    (Person Kind : Type)
    (knowledge desire : Person)
    (fruit : Kind)
    (material aspect : Person → Kind)
    (same : material knowledge = fruit ∧ material desire = fruit)
    (different : aspect knowledge ≠ aspect desire)
    : (material knowledge = material desire ∧ knowledge ≠ desire) ∧ ¬ (∀ x y, material x = material y → aspect x = aspect y) := by
  exact knowing_a_thing_and_desiring_it_can_share_their_material_object_with_different_formal_aspects Person Kind knowledge desire fruit material aspect same different

/-- ST I. 79.11, arg. 3 Does the sensory pair transfer. -/
theorem the_distinct_sensory_offices_of_imagination_and_estimation_would_imply_two_intellectual_powers_only_if_the_correspondence_preserved_every_distinction
    (Person Kind : Type)
    (picture estimate contemplate act : Person)
    (power : Person → Kind)
    (sensory : power picture ≠ power estimate)
    (uses : power contemplate = power act)
    : (picture ≠ estimate ∧ power contemplate = power act) ∧ ¬ (power picture ≠ power estimate → power contemplate ≠ power act) := by
  exact ⟨⟨fun e => sensory (congrArg power e),uses⟩,fun transfer => transfer sensory uses⟩

/-- ST I. 79.11, s. c. The customary statement about extension. -/
theorem extending_the_end_of_an_intellectual_judgment_to_action_can_leave_its_power_and_its_known_truth_in_place
    (Person Kind : Type)
    (contemplating directing : Person)
    (content power : Person → Kind)
    (forAction : Person → Prop)
    (same : content contemplating = content directing ∧ power contemplating = power directing)
    (ends : ¬ forAction contemplating ∧ forAction directing)
    : (contemplating ≠ directing ∧ content contemplating = content directing ∧ power contemplating = power directing) ∧ ¬ (∀ x y, power x = power y → (forAction x ↔ forAction y)) := by
  exact ⟨⟨fun e => ends.1 (e ▸ ends.2),same.1,same.2⟩,fun all => ends.1 ((all _ _ same.2).2 ends.2)⟩

/-- ST I. 79.11, s. c. Aristotle’s example behind Albert’s reference. -/
theorem aristotles_case_of_incontinence_separates_the_intellectual_direction_to_avoid_something_from_its_actual_avoidance
    (Person Kind : Type)
    (chooser : Person)
    (course : Kind)
    (judgesAvoid followsDesire avoids : Person → Kind → Prop)
    (warning : judgesAvoid chooser course)
    (attraction : followsDesire chooser course)
    (action : ∀ p k, followsDesire p k → ¬ avoids p k)
    : (judgesAvoid chooser course ∧ ¬ avoids chooser course) ∧ ¬ (∀ p k, judgesAvoid p k → avoids p k) := by
  have n := action _ _ attraction
  exact ⟨⟨warning,n⟩,fun all => n (all _ _ warning)⟩

/-- ST I. 79.11, co. What is incidental to the visible. -/
theorem differences_of_size_or_of_the_kind_of_thing_seen_do_not_split_the_power_of_seeing_color
    (Person Kind : Type)
    (large small : Person)
    (visible size faculty : Person → Kind)
    (color : visible large = visible small)
    (dimensions : size large ≠ size small)
    (relevance : ∀ x y, visible x = visible y → faculty x = faculty y)
    : (faculty large = faculty small ∧ size large ≠ size small) ∧ ¬ (∀ x y, size x ≠ size y → faculty x ≠ faculty y) := by
  exact different_sizes_and_acquired_skills_of_colored_subjects_need_not_specify_different_acts_of_sight Person Kind large small visible size faculty color dimensions relevance

/-- ST I. 79.11, co. One truth considered under two ends. -/
theorem ordering_a_known_truth_to_work_changes_the_end_of_the_act_without_changing_the_intellectual_power_that_knows_it
    (Person Kind : Type)
    (practical speculative : Person)
    (truth : Kind)
    (objectOf : Person → Kind)
    (facultyFor : Kind → Person)
    (exercised : Person → Person)
    (forAction : Person → Prop)
    (p : objectOf practical = truth)
    (s : objectOf speculative = truth)
    (criterion : ∀ a, exercised a = facultyFor (objectOf a))
    (ends : forAction practical ∧ ¬ forAction speculative)
    : (exercised practical = exercised speculative ∧ practical ≠ speculative) ∧ (forAction practical ∧ ¬ forAction speculative) := by
  have h := practical_and_speculative_thought_share_a_formal_object Person Kind practical speculative truth objectOf facultyFor exercised p s criterion
  exact ⟨⟨h,fun e => ends.2 (e ▸ ends.1)⟩,ends⟩

/-- ST I. 79.11, ad 1 What moves by directing. -/
theorem an_intellect_can_direct_the_same_motion_executed_by_another_principle
    (Person Kind : Type)
    (intellect executor : Person)
    (task : Kind)
    (directs performs : Person → Kind → Prop)
    (judgment : directs intellect task)
    (performance : performs executor task)
    (cognitive : ¬ performs intellect task)
    : (directs intellect task ∧ performs executor task ∧ intellect ≠ executor) ∧ ¬ (∀ a k, directs a k → performs a k) := by
  exact ⟨⟨judgment,performance,fun e => cognitive (e ▸ performance)⟩,fun all => cognitive (all _ _ judgment)⟩

/-- ST I. 79.11, ad 2 Two directions of inclusion. -/
theorem the_truth_someone_desires_to_know_and_the_good_someone_recognizes_as_to_be_done_fall_under_distinct_relations
    (Person Kind : Type)
    (learner chooser : Person)
    (truth goodCourse : Kind)
    (desirable intelligible : Kind → Prop)
    (desires knows : Person → Kind → Prop)
    (forWork : Kind → Prop)
    (knowledgeGood : desirable truth)
    (desire : ∀ k, desirable k → desires learner k)
    (practicalGood : intelligible goodCourse ∧ forWork goodCourse)
    (judgment : ∀ k, intelligible k → forWork k → knows chooser k)
    : (desires learner truth ∧ desirable truth) ∧ (knows chooser goodCourse ∧ forWork goodCourse) := by
  exact ⟨⟨desire _ knowledgeGood,knowledgeGood⟩,judgment _ practicalGood.1 practicalGood.2,practicalGood.2⟩

/-- ST I. 79.11, ad 3 Which differences divide powers. -/
theorem converging_on_intelligible_truth_can_unify_intellectual_acts_whose_sensory_antecedents_require_different_powers
    (Person Kind : Type)
    (appearance danger : Person)
    (sensory intellectual : Person → Kind)
    (organs : sensory appearance ≠ sensory danger)
    (reason : intellectual appearance = intellectual danger)
    : (appearance ≠ danger ∧ intellectual appearance = intellectual danger) ∧ ¬ (∀ x y, sensory x ≠ sensory y → intellectual x ≠ intellectual y) := by
  exact ⟨⟨fun e => organs (congrArg sensory e),reason⟩,fun all => all _ _ organs reason⟩

end Aquinas.Prima
