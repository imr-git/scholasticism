import Scholasticism.Aquinas.TheEmpyreanArgumentsFromGenesisAndTheOrderOfGlory

namespace Aquinas.Prima

/-- ST I. 66.4, arg. 1 Augustine’s two creatures. -/
theorem describing_two_creatures_as_without_times_excludes_their_beginning_with_time_only_if_the_description_has_that_temporal_force
    (Kind : Type)
    (angel matter firstTime : Kind)
    (withoutTimes : Kind → Prop)
    (starts : Kind → Nat)
    (augustine : withoutTimes angel ∧ withoutTimes matter)
    (strongReading : ∀ x, withoutTimes x → starts x ≠ starts firstTime)
    : starts matter ≠ starts firstTime ∧ starts angel ≠ starts firstTime := by
  exact ⟨strongReading _ augustine.2,strongReading _ augustine.1⟩

/-- ST I. 66.4, arg. 2 Before the first day and night. -/
theorem a_stage_without_day_or_night_excludes_time_only_if_the_named_divisions_are_already_necessary_for_every_temporal_stage
    (Kind : Type)
    (first : Kind)
    (temporal day night : Kind → Prop)
    (beforeLight : ¬ day first ∧ ¬ night first)
    (allDivided : ∀ s, temporal s → day s ∨ night s)
    : ¬ temporal first := by
  intro t
  exact (allDivided _ t).elim beforeLight.1 beforeLight.2

/-- ST I. 66.4, arg. 3 The alleged clock at the beginning. -/
theorem identifying_temporal_measure_with_the_motion_of_the_second_day_firmament_would_exclude_time_before_that_motion
    (Kind : Type)
    (first second : Kind)
    (date : Kind → Nat)
    (temporal : Kind → Prop)
    (days : date first < date second)
    (tracking : ∀ s, temporal s → date second ≤ date s)
    : ¬ temporal first := by
  exact fun t => (Nat.not_le_of_lt days) (tracking _ t)

/-- ST I. 66.4, arg. 4 What belongs on the list?. -/
theorem priority_of_motion_to_time_gives_motion_a_place_on_the_list_of_first_things_only_if_the_list_is_closed_under_that_priority
    (Kind : Type)
    (motion time : Kind)
    (prior : Kind → Kind → Prop)
    (listed : Kind → Prop)
    (measure : prior motion time)
    (list : listed time)
    (closure : ∀ x y, prior x y → listed y → listed x)
    : listed motion ∧ (¬ listed motion → ¬ (∀ x y, prior x y → listed y → listed x)) := by
  exact ⟨closure _ _ measure list,fun n all => n (all _ _ measure list)⟩

/-- ST I. 66.4, arg. 5 Time and place. -/
theorem the_extrinsic_character_of_both_measures_implies_a_separate_listing_for_place_only_if_that_character_settles_membership
    (Kind : Type)
    (time place : Kind)
    (exterior listed : Kind → Prop)
    (measures : exterior time ∧ exterior place)
    (enumerated : listed time)
    (uniform : ∀ x y, exterior x → exterior y → listed x → listed y)
    : listed place := by
  exact uniform _ _ measures.1 measures.2 enumerated

/-- ST I. 66.4, s. c. The reference in the Leonine margin. -/
theorem the_temporal_reading_of_the_beginning_locates_both_orders_at_one_origin_without_identifying_augustines_three_interpretations
    (Kind : Type)
    (angel body timeReading priorityReading wordReading : Kind)
    (proposed followed : Kind → Prop)
    (begins : Kind → Nat)
    (firstTime : Nat)
    (alternatives : proposed priorityReading ∧ proposed wordReading)
    (selection : followed timeReading)
    (temporal : followed timeReading → begins angel = firstTime ∧ begins body = firstTime)
    (meanings : timeReading ≠ priorityReading ∧ timeReading ≠ wordReading)
    : (begins angel = begins body ∧ begins angel = firstTime) ∧ (proposed priorityReading ∧ proposed wordReading) ∧ timeReading ≠ priorityReading ∧ timeReading ≠ wordReading := by
  have h := temporal selection
  exact ⟨⟨h.1.trans h.2.symm,h.1⟩,alternatives,meanings⟩

/-- ST I. 66.4, co. Why the fourfold list can include time. -/
theorem the_interval_before_the_later_formation_requires_some_temporal_measure_on_the_reading_that_admits_an_earlier_stage
    (Kind : Type)
    (stage : Kind)
    (early duration measurable firmamentClock : Kind → Prop)
    (sequence : early stage)
    (interval : ∀ s, early s → duration s)
    (counting : ∀ s, duration s → measurable s)
    (alternative : ¬ firmamentClock stage)
    : (measurable stage ∧ ¬ firmamentClock stage) ∧ ¬ (∀ s, measurable s → firmamentClock s) := by
  have h := temporal_priority_requires_a_measure_of_duration Kind early duration measurable interval counting stage sequence
  exact ⟨⟨h,alternative⟩,fun all => alternative (all _ h)⟩

/-- ST I. 66.4, co. What Augustine counts as first. -/
theorem priority_in_origin_allows_two_first_principles_to_precede_their_formation_and_time_without_an_earlier_duration
    (Kind : Type)
    (angel matter formation time : Kind)
    (naturalPriority : Kind → Kind → Prop)
    (begins : Kind → Nat)
    (principles : naturalPriority angel time ∧ naturalPriority matter formation)
    (simultaneous : begins angel = begins time ∧ begins matter = begins formation)
    : (naturalPriority angel time ∧ ¬ (begins angel < begins time)) ∧ (naturalPriority matter formation ∧ ¬ (begins matter < begins formation)) := by
  exact ⟨⟨principles.1,fun h => (Nat.ne_of_lt h) simultaneous.1⟩,principles.2,fun h => (Nat.ne_of_lt h) simultaneous.2⟩

/-- ST I. 66.4, ad 1 The scope of Augustine’s denial. -/
theorem what_is_prior_to_the_measure_of_its_own_change_in_origin_need_not_exist_for_a_time_before_that_measure
    (Kind : Type)
    (subject change : Kind)
    (presupposes : Kind → Kind → Prop)
    (begins : Kind → Nat)
    (dependence : presupposes change subject)
    (boundary : begins subject = begins change)
    : presupposes change subject ∧ ¬ (begins subject < begins change) ∧ ¬ (∀ x y, presupposes y x → begins x < begins y) := by
  have n := fun h => (Nat.ne_of_lt h) boundary
  exact ⟨dependence,n,fun all => n (all _ _ dependence)⟩

/-- ST I. 66.4, ad 2 An interval before its familiar division. -/
theorem elapsed_time_can_precede_its_later_day_and_night_divisions_as_the_earliest_days_precede_their_stellar_markers
    (Kind : Type)
    (first later : Kind)
    (elapsed dayOrNight : Kind → Prop)
    (early : elapsed first)
    (beforeDivision : ¬ dayOrNight first)
    (subsequent : elapsed later ∧ dayOrNight later)
    : ¬ (∀ t, elapsed t → dayOrNight t) ∧ (elapsed later ∧ dayOrNight later) ∧ first ≠ later := by
  have h := Lombard.the_first_days_precede_their_stellar_markers first elapsed dayOrNight early beforeDivision
  exact ⟨h,subsequent,fun e => beforeDivision (e.symm ▸ subsequent.2)⟩

/-- ST I. 66.4, ad 3 Which motion first supplies a number?. -/
theorem a_succession_of_angelic_acts_can_supply_the_first_before_and_after_even_if_the_firmament_does_not_yet_move
    (Kind : Type)
    (thought desire firstSphere : Kind)
    (instant : Kind → Nat)
    (belongsToSphere : Kind → Prop)
    (succession : instant thought < instant desire)
    (priorToSphere : instant desire < instant firstSphere)
    (astronomical : ∀ x, belongsToSphere x → instant firstSphere ≤ instant x)
    : (instant thought < instant firstSphere ∧ ¬ belongsToSphere thought) ∧ (∃ a b, instant a < instant b ∧ ¬ belongsToSphere a ∧ ¬ belongsToSphere b) := by
  have t := Nat.lt_trans succession priorToSphere
  have n := fun h => (Nat.not_le_of_lt t) (astronomical _ h)
  have d := fun h => (Nat.not_le_of_lt priorToSphere) (astronomical _ h)
  exact ⟨⟨t,n⟩,⟨thought,desire,succession,n,d⟩⟩

/-- ST I. 66.4, ad 4 Why list time and omit motion?. -/
theorem a_common_measure_applies_to_more_than_the_motion_belonging_to_one_moving_subject
    (Kind : Type)
    (first second : Kind)
    (timed byThisMotion : Kind → Prop)
    (firstMovement : byThisMotion first ∧ timed first)
    (secondMovement : timed second ∧ ¬ byThisMotion second)
    : (timed first ∧ timed second) ∧ first ≠ second ∧ ¬ (∀ x, timed x → byThisMotion x) := by
  exact ⟨⟨firstMovement.2,secondMovement.1⟩,fun e => secondMovement.2 (e ▸ firstMovement.1),fun all => secondMovement.2 (all _ secondMovement.1)⟩

/-- ST I. 66.4, ad 5 Place as a whole and time at its beginning. -/
theorem a_simultaneously_given_container_and_a_duration_actual_only_at_each_present_have_different_modes_of_concreation
    (Kind : Type)
    (first later : Nat)
    (here there : Kind)
    (holdsPlace : Kind → Nat → Prop)
    (actualMoment : Nat → Nat → Prop)
    (succession : first < later)
    (simultaneous : holdsPlace here first ∧ holdsPlace there first)
    (now : ∀ i t, actualMoment i t ↔ i = t)
    : (holdsPlace here first ∧ holdsPlace there first) ∧ actualMoment first first ∧ ¬ actualMoment later first ∧ ¬ (∀ i, actualMoment i first) := by
  have n := fun h => (Nat.ne_of_lt succession) ((now _ _).1 h).symm
  exact ⟨simultaneous,(now _ _).2 rfl,n,fun all => n (all _)⟩

end Aquinas.Prima
