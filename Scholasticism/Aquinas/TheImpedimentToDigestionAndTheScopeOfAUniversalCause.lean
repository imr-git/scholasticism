import Scholasticism.Aquinas.ThePhysicianTheTeacherAndTheReachOfAPlan

namespace Aquinas.Prima

/-- ST I. 103.7, arg. 1 The reach of the inference from the good. -/
theorem ordering_by_the_good_would_exclude_all_evil_only_if_the_whole_order_preserved_every_good_due_to_each_particular
    (Subject Feature : Type)
    (patient : Subject)
    (health : Feature)
    (ordered : Subject → Prop)
    (due has : Subject → Feature → Prop)
    (inOrder : ordered patient)
    (privation : due patient health ∧ ¬ has patient health)
    : ¬ (∀ x f, ordered x → due x f → has x f) ∧ (∃ x f, ordered x ∧ due x f ∧ ¬ has x f) := by
  exact ⟨fun all => privation.2 (all _ _ inOrder privation.1),⟨_,_,inOrder,privation⟩⟩

/-- ST I. 103.7, arg. 2 Preordination and chance. -/
theorem a_single_unqualified_sense_of_chance_would_make_a_chance_event_a_counterexample_to_universal_preordination
    (Event : Type)
    (occurrence : Event)
    (chance planned : Event → Prop)
    (surprise : chance occurrence)
    (exclusive : ∀ e, planned e → ¬ chance e)
    : ¬ (∀ e, planned e) ∧ ¬ planned occurrence := by
  have h := chance_would_be_excluded_if_an_event_provided_for_in_any_respect_could_not_be_accidental_in_any_respect Event occurrence chance planned surprise exclusive
  exact ⟨h,fun p => exclusive _ p surprise⟩

/-- ST I. 103.7, arg. 3 An immutable order and various modes. -/
theorem invariance_of_the_assignment_of_modes_does_not_force_the_necessary_mode_on_a_second_effect_assigned_a_different_mode
    (Event Mode : Type)
    (first second : Event)
    (assigned actual : Event → Mode)
    (stable : ∀ e, actual e = assigned e)
    (two : assigned first ≠ assigned second)
    : actual first ≠ actual second ∧ ¬ (∀ e, actual e = actual first) := by
  exact stability_of_the_correspondence_between_planned_and_actual_modes_is_compatible_with_two_different_actual_modes Event Mode first second assigned actual stable two

/-- ST I. 103.7, s. c. Mordecai’s prayer. -/
theorem mordecais_petition_can_affirm_human_attempts_at_destruction_while_denying_that_any_adversary_can_prevent_the_intended_rescue
    (Agent : Type)
    (enemy : Agent)
    (threatens canPrevent : Agent → Prop)
    (rescueIntended : Prop)
    (attack : threatens enemy)
    (purpose : rescueIntended)
    (dominion : ∀ a, rescueIntended → ¬ canPrevent a)
    : (threatens enemy ∧ ¬ canPrevent enemy) ∧ ¬ (∃ a, canPrevent a) := by
  exact ⟨⟨attack,dominion _ purpose⟩,fun ⟨a,h⟩ => dominion a purpose h⟩

/-- ST I. 103.7, co. Indigestion as an impeded effect. -/
theorem coarse_food_can_explain_an_indigestion_outside_the_nutritive_power_while_its_own_causal_order_falls_within_the_universal_order
    (Event Cause : Type)
    (indigestion : Event)
    (nutrition coarseFood : Cause)
    (inCause : Event → Cause → Prop)
    (universal : Event → Prop)
    (failure : ¬ inCause indigestion nutrition)
    (obstruction : inCause indigestion coarseFood)
    (scope : ∀ e c, inCause e c → universal e)
    : (¬ inCause indigestion nutrition ∧ universal indigestion) ∧ nutrition ≠ coarseFood := by
  have h := an_event_outside_one_particular_order_can_remain_in_universal_order Event Cause indigestion nutrition coarseFood inCause universal failure obstruction scope
  exact ⟨h,fun e => failure (e ▸ obstruction)⟩

/-- ST I. 103.7, co. The two cases exhaust the event. -/
theorem universal_reduction_of_impeding_causes_closes_the_case_even_when_the_normal_particular_cause_fails
    (Event Cause : Type)
    (regular universal : Event → Prop)
    (responsible : Cause → Event → Prop)
    (subordinate : Cause → Prop)
    (normal : ∀ e, regular e → universal e)
    (impeded : ∀ e, ¬ regular e → (∃ c, responsible c e))
    (reach : ∀ c, subordinate c)
    (inclusion : ∀ c e, subordinate c → responsible c e → universal e)
    : ∀ e, universal e := by
  intro e
  by_cases n : regular e
  · exact normal _ n
  · obtain ⟨c,h⟩ := impeded _ n
    exact inclusion _ _ (reach _) h

/-- ST I. 103.7, ad 1 An evil in a good subject. -/
theorem the_good_subject_required_by_the_particular_privation_keeps_an_existing_evil_within_the_order_of_being
    (Thing Feature : Type)
    (patient : Thing)
    (quality : Feature)
    (evilIn capacity : Thing → Feature → Prop)
    (good ordered : Thing → Prop)
    (lack : evilIn patient quality)
    (due : ∀ x f, evilIn x f → capacity x f)
    (reception : ∀ x f, capacity x f → good x)
    (being : ∀ x, good x → ordered x)
    : (evilIn patient quality ∧ good patient ∧ ordered patient) ∧ ¬ (∀ x f, evilIn x f → ¬ ordered x) := by
  have g := the_subject_of_a_privation_is_good_in_a_respect Thing Feature evilIn capacity good due reception patient quality lack
  exact ⟨⟨lack,g,being _ g⟩,fun h => h _ _ lack (being _ g)⟩

/-- ST I. 103.7, ad 2 Augustine’s use of chance. -/
theorem a_chance_event_for_the_particular_agent_can_still_belong_to_the_providence_under_which_augustine_denies_absolute_chance
    (Event : Type)
    (meeting : Event)
    (withinLocal provided absoluteChance : Event → Prop)
    (miss : ¬ withinLocal meeting)
    (providence : ∀ e, provided e)
    (random : ∀ e, absoluteChance e → ¬ provided e)
    : (¬ withinLocal meeting ∧ provided meeting ∧ ¬ absoluteChance meeting) ∧ ¬ (∀ e, ¬ withinLocal e → absoluteChance e) := by
  have n := fun h => random _ h (providence meeting)
  exact ⟨⟨miss,providence _,n⟩,fun all => n (all _ miss)⟩

/-- ST I. 103.7, ad 3 The cause of contingency. -/
theorem a_contingent_proximate_failure_can_itself_be_provided_for_without_making_its_outcome_necessary
    (Event : Type)
    (failure : Event)
    (provided occurs contingent necessary : Event → Prop)
    (caseFact : provided failure)
    (scope : ∀ e, provided e → occurs e ∧ contingent e)
    (excludes : ∀ e, contingent e → ¬ necessary e)
    : (occurs failure ∧ contingent failure) ∧ ¬ (∀ e, provided e → necessary e) := by
  have h := an_infallibly_realized_order_can_include_an_event_willed_to_happen_contingently Event failure provided occurs contingent necessary caseFact scope excludes
  exact ⟨⟨h.1,(scope _ caseFact).2⟩,h.2⟩

end Aquinas.Prima
