import Scholasticism.Aquinas.SupplementMotionAndItsEnds
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

namespace Aquinas.Supplement

/-- ST Suppl. 84.3, arg. 1 Augustine’s account of obedience to the will. -/
theorem instantaneous_intention_transfers_to_arrival_only_with_exact_synchronization
    (decision movementStart arrival : Nat)
    (will : decision = movementStart)
    (synchronization : arrival = decision)
    : arrival = movementStart := synchronization.trans will

/-- ST Suppl. 84.3, arg. 2 The argument from movement through a void. -/
theorem a_resistance_law_with_only_a_medium_term_would_assign_zero_time_to_an_unresisting_medium
    (resistance scale elapsed : Nat)
    (vacant : resistance = 0)
    (soleTerm : elapsed = scale * resistance)
    : elapsed = 0 := by simp [soleTerm,vacant]

/-- ST Suppl. 84.3, arg. 3 The appeal to incomparable motive power. -/
theorem a_zero_time_conclusion_from_unbounded_speed_requires_going_beyond_every_finite_bound
    (speed : Nat)
    : ∃ bound, speed < bound := ⟨speed + 1,by omega⟩

/-- ST Suppl. 84.3, arg. 4 The near and the distant. -/
theorem equal_arrival_time_for_near_and_far_distances_conflicts_with_positive_additional_travel_time
    (nearTime extra farTime : Nat)
    (travel : farTime = nearTime + extra)
    (further : 0 < extra)
    : nearTime ≠ farTime := by omega

/-- ST Suppl. 84.3, arg. 5 No more time in the Apocalypse. -/
theorem abolition_of_celestial_time_would_exclude_duration_only_if_it_exhausted_all_temporal_order
    (celestial succession movement : Prop)
    (reading : ¬ celestial)
    (singleClock : succession → celestial)
    (timed : movement → succession)
    : ¬ movement := fun h => reading (singleClock (timed h))

/-- ST Suppl. 84.3, s. c. 1 Space, motion and time divided together. -/
theorem two_strictly_ordered_stages_of_a_traversal_cannot_be_measured_by_one_instant
    (start middle finish : Nat)
    (stages : start < middle ∧ middle < finish)
    : start ≠ finish := three_operations_with_strictly_ordered_dates_occupy_more_than_one_instant start middle finish stages

/-- ST Suppl. 84.3, s. c. 2 Motion in progress and motion completed. -/
theorem a_body_wholly_at_the_destination_cannot_still_have_a_part_at_a_different_origin
    (Kind : Type)
    (leftPart : Kind)
    (origin destination : Nat)
    (site : Kind → Nat)
    (distinct : origin ≠ destination)
    (inTransit : site leftPart = origin)
    : ¬ (∀ k, site k = destination) := fun done => distinct (inTransit.symm.trans (done leftPart))

/-- ST Suppl. 84.3, co. Intention directed elsewhere and a body’s motion. -/
theorem redirecting_attention_to_a_distant_place_can_leave_the_knower_at_one_unchanged_site
    (Kind : Type)
    (before after : Kind)
    (subjectSite intendedSite : Kind → Nat)
    (remains : subjectSite before = subjectSite after)
    (redirects : intendedSite before ≠ intendedSite after)
    : ¬ (∀ a b, subjectSite a = subjectSite b → intendedSite a = intendedSite b) := fun h => redirects (h _ _ remains)

/-- ST Suppl. 84.3, co. The passage through intervening places. -/
theorem a_continuous_bodily_trajectory_reaches_each_strictly_intermediate_position_at_an_interior_time
    (path : Real → Real)
    (start finish target : Real)
    (ordered : start ≤ finish)
    (continuous : ContinuousOn path (Set.Icc start finish))
    (between : path start < target ∧ target < path finish)
    : ∃ t, start < t ∧ t < finish ∧ path t = target := by
  obtain ⟨t,ht,atTarget⟩ := intermediate_value_Icc ordered continuous (show target ∈ Set.Icc (path start) (path finish) from ⟨between.1.le,between.2.le⟩)
  have afterStart : start ≠ t := by
    intro eq
    subst t
    exact (ne_of_lt between.1) atTarget
  have beforeEnd : t ≠ finish := by
    intro eq
    subst t
    exact (ne_of_gt between.2) atTarget
  exact ⟨t,lt_of_le_of_ne ht.1 afterStart,lt_of_le_of_ne ht.2 beforeEnd,atTarget⟩

/-- ST Suppl. 84.3, co. One instant considered in different ways. -/
theorem different_descriptions_of_a_single_instant_do_not_allow_two_distinct_sites_at_that_instant
    (Kind : Type)
    (first last : Kind)
    (instant : Kind → Nat)
    (position : Nat → Nat)
    (oneTime : instant first = instant last)
    : position (instant first) = position (instant last) := congrArg position oneTime

/-- ST Suppl. 84.3, co. Imperceptible time remains divisible. -/
theorem positive_journeys_shorter_than_any_assigned_perceptual_limit_can_still_have_different_durations
    (threshold : Real)
    (perceptible : 0 < threshold)
    : ∃ fast slow, 0 < fast ∧ fast < slow ∧ slow < threshold := ⟨threshold / 4,threshold / 2,by linarith,by linarith,by linarith⟩

/-- ST Suppl. 84.3, ad 1 Immediately in ordinary speech. -/
theorem an_imperceptibly_short_delay_can_be_called_immediate_without_duration_equal_to_zero
    (delay threshold : Nat)
    (duration : 0 < delay ∧ delay < threshold)
    : ¬ threshold ≤ delay ∧ delay ≠ 0 := ⟨the_pauline_image_of_an_eyeblink_is_compatible_with_an_interval_below_a_perceptual_threshold delay threshold duration.2,Nat.ne_of_gt duration.1⟩

/-- ST Suppl. 84.3, ad 1 Augustine’s words as a claim about orderly willing. -/
theorem a_will_directed_to_a_feasible_arrival_time_can_be_fulfilled_after_a_positive_journey
    (departure duration appointed arrival : Nat)
    (positive : 0 < duration)
    (wellOrdered : appointed = departure + duration)
    (realised : arrival = appointed)
    : arrival = appointed ∧ departure < arrival := by omega

/-- ST Suppl. 84.3, ad 2 The rejected additive interpretation. -/
theorem a_delay_distributed_over_the_motion_is_distinct_from_an_extra_segment_appended_after_it
    (first second delay : Nat)
    (positive : 0 < delay)
    : first < first + delay ∧ (first + delay) + (second + delay) = (first + second) + (delay + delay) := by omega

/-- ST Suppl. 84.3, ad 2 The three cases of resistance. -/
theorem removing_medium_resistance_can_remove_all_hindrance_in_one_case_and_leave_a_positive_floor_in_another
    (mobile medium : Nat)
    (internal : 0 < mobile)
    (smallMedium : medium ≤ mobile)
    : Nat.max mobile medium = mobile ∧ 0 < Nat.max mobile 0 ∧ Nat.max 0 0 = 0 := by simp [Nat.max_eq_left smallMedium,internal]

/-- ST Suppl. 84.3, ad 3 What even unlimited motive power would have to change. -/
theorem greater_motive_power_cannot_make_distinct_endpoint_positions_one_instant_for_a_single_valued_trajectory
    (start finish : Nat)
    (site : Nat → Nat)
    (different : site start ≠ site finish)
    : start ≠ finish := fun h => different (congrArg site h)

/-- ST Suppl. 84.3, ad 4 The limit of a perceptual comparison. -/
theorem two_subthreshold_travel_times_can_differ_by_a_positive_subthreshold_amount
    (threshold : Real)
    (positive : 0 < threshold)
    : ∃ fast slow, fast < slow ∧ slow < threshold ∧ 0 < slow - fast ∧ slow - fast < threshold := by
  obtain ⟨fast,slow,hf,hs,ht⟩ := positive_journeys_shorter_than_any_assigned_perceptual_limit_can_still_have_different_durations threshold positive
  exact ⟨fast,slow,hs,ht,by linarith,by linarith⟩

/-- ST Suppl. 84.3, ad 5 Two measures of time. -/
theorem a_stopped_celestial_clock_can_coexist_with_an_ordered_before_and_after_in_local_motion
    (first last : Nat)
    (celestialClock : Nat → Nat)
    (localOrder : first < last)
    (stopped : celestialClock first = celestialClock last)
    : (∃ a b, a < b ∧ celestialClock a = celestialClock b) ∧ first ≠ last := ⟨⟨first,last,localOrder,stopped⟩,Nat.ne_of_lt localOrder⟩

end Aquinas.Supplement
