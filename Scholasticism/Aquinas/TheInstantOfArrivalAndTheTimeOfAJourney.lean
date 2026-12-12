import Scholasticism.Aquinas.AContinuousPassageAndAChangeBetweenEndpoints

namespace Aquinas.Prima

/-- ST I. 53.3, arg. 1 What incomparability would have to mean. -/
theorem a_positive_transit_time_is_comparable_to_another_positive_time_even_when_the_motion_is_very_fast
    (bodyTime spiritTime : Real)
    (bodily : 0 < bodyTime)
    (incomparable : ¬ (∃ ratio : Real, 0 < ratio ∧ spiritTime = ratio * bodyTime))
    : ¬ 0 < spiritTime := by
  intro positive
  apply incomparable
  exact ⟨spiritTime/bodyTime,div_pos positive bodily,(div_mul_cancel₀ spiritTime (ne_of_gt bodily)).symm⟩

/-- ST I. 53.3, arg. 2 A comparison with illumination. -/
theorem instantaneity_in_the_historical_example_of_illumination_transfers_only_if_greater_simplicity_preserves_the_time_class
    (Kind : Type)
    (light journey : Kind)
    (simpler : Kind → Kind → Prop)
    (instantaneous : Kind → Prop)
    (optics : instantaneous light)
    (ordering : simpler journey light)
    (transfer : ∀ x y, simpler x y → instantaneous y → instantaneous x)
    : instantaneous light ∧ instantaneous journey := by
  exact ⟨optics,transfer _ _ ordering optics⟩

/-- ST I. 53.3, arg. 3 The proposed exhaustive division of stages. -/
theorem if_every_earlier_stage_is_either_wholly_at_origin_or_divides_the_agent_the_objection_leaves_only_rest_before_arrival
    (Kind : Type)
    (finish : Kind)
    (prior origin splitField divided : Kind → Prop)
    (stages : ∀ t, prior t → origin t ∨ splitField t)
    (inference : ∀ t, splitField t → divided t)
    (nature : ∀ t, ¬ divided t)
    (boundary : ¬ origin finish)
    : (∀ t, prior t → origin t) ∧ ¬ prior finish := by
  have rest : ∀ t, prior t → origin t := fun t h => (stages _ h).resolve_right (fun s => nature _ (inference _ s))
  exact ⟨rest,fun h => boundary (rest _ h)⟩

/-- ST I. 53.3, s. c. Counting two ordered stages. -/
theorem time_as_the_number_of_before_and_after_applies_to_an_ordered_change_of_place
    (first last : Nat)
    (counted : Nat → Nat → Prop)
    (change : first < last)
    (measure : ∀ u v, u < v → counted u v)
    : counted first last ∧ first ≠ last := by
  exact ⟨measure _ _ change,Nat.ne_of_lt change⟩

/-- ST I. 53.3, co. The case of illumination or a new substantial form. -/
theorem a_predicate_may_hold_before_every_instant_below_a_boundary_without_having_a_last_prior_instant
    (boundary : Real)
    (oldState newState : Real → Prop)
    (before : ∀ t, t < boundary → oldState t)
    (arrival : newState boundary ∧ ¬ oldState boundary)
    : (∀ t, t < boundary → (∃ s, t < s ∧ s < boundary ∧ oldState s)) ∧ (newState boundary ∧ ¬ oldState boundary) := by
  refine ⟨?_,arrival⟩
  intro t lt
  obtain ⟨s,ts,sb⟩ := exists_between lt
  exact ⟨s,ts,sb,before _ sb⟩

/-- ST I. 53.3, co. Rest on the whole interval and rest short of its boundary. -/
theorem remaining_at_the_origin_on_an_interval_including_its_last_instant_contradicts_arrival_elsewhere_at_that_instant
    (Person Kind : Type)
    (finish : Person)
    (origin goal : Kind)
    (inRest : Person → Prop)
    (position : Person → Kind)
    (distinct : origin ≠ goal)
    (last : position finish = goal)
    (rest : ∀ t, inRest t → position t = origin)
    : ¬ inRest finish ∧ ¬ (∀ t, inRest t) := by
  have no := fun h => distinct ((rest _ h).symm.trans last)
  exact ⟨no,fun all => no (all _)⟩

/-- ST I. 53.3, co. A journey’s own succession. -/
theorem the_last_presence_at_an_origin_and_the_first_presence_at_a_distinct_goal_must_have_distinct_dates
    (Person Kind : Type)
    (origin goal : Kind)
    (departure arrival : Person)
    (site : Person → Kind)
    (first : site departure = origin)
    (last : site arrival = goal)
    (different : origin ≠ goal)
    : departure ≠ arrival ∧ ¬ (∃ t, t = departure ∧ t = arrival) := by
  have n := two_diverse_places_require_distinct_instants Kind Person origin goal departure arrival site first last different
  exact ⟨n,fun ⟨t,d,a⟩ => n (d.symm.trans a)⟩

/-- ST I. 53.3, co. Which clock measures the motion. -/
theorem a_successive_local_clock_can_register_two_stages_even_if_the_heavenly_clock_has_the_same_reading_at_both
    (first last : Nat)
    (celestial localClock : Nat → Nat)
    (ordered : first < last)
    (fixedReading : celestial first = celestial last)
    (localChange : localClock first ≠ localClock last)
    : ((∃ u v, u < v ∧ celestial u = celestial v) ∧ first ≠ last) ∧ ¬ (∀ u v, celestial u = celestial v → localClock u = localClock v) := by
  have h := Aquinas.Supplement.a_stopped_celestial_clock_can_coexist_with_an_ordered_before_and_after_in_local_motion first last celestial ordered fixedReading
  exact ⟨h,fun rule => localChange (rule _ _ fixedReading)⟩

/-- ST I. 53.3, ad 1 Why the two time orders differ. -/
theorem a_discrete_successor_order_cannot_preserve_and_reflect_all_the_intermediate_stages_of_a_dense_interval
    (n : Nat)
    (start finish : Real)
    (stageFor : Real → Nat)
    (ordered : start < finish)
    : ¬ (∀ t, start < t → t < finish → n < stageFor t ∧ stageFor t < n + 1) := by
  obtain ⟨t,s,f⟩ := exists_between ordered
  intro rule
  obtain ⟨left,right⟩ := rule t s f
  omega

/-- ST I. 53.3, ad 1 Choosing a pace at a fixed capacity. -/
theorem two_feasible_journeys_of_one_power_can_have_different_durations_when_the_will_determines_their_pace
    (quick slow : Nat)
    (feasible chosenFirst chosenSecond : Nat → Prop)
    (options : feasible quick ∧ feasible slow)
    (durations : 0 < quick ∧ quick < slow)
    (elections : chosenFirst quick ∧ chosenSecond slow)
    : ((feasible quick ∧ chosenFirst quick) ∧ (feasible slow ∧ chosenSecond slow)) ∧ ¬ (∀ u v, feasible u → feasible v → u = v) := by
  exact ⟨⟨⟨options.1,elections.1⟩,options.2,elections.2⟩,fun all => (Nat.ne_of_lt durations.2) (all _ _ options.1 options.2)⟩

/-- ST I. 53.3, ad 2 What terminates a prior change. -/
theorem illumination_as_a_terminal_alteration_and_local_motion_in_its_own_right_have_different_temporal_roles
    (Kind : Type)
    (light journey : Kind)
    (terminal localMove instantExample : Kind → Prop)
    (optical : terminal light ∧ instantExample light)
    (journeyCase : localMove journey ∧ ¬ terminal journey)
    (classRule : ∀ x, instantExample x → terminal x)
    : (light ≠ journey ∧ localMove journey) ∧ ¬ instantExample journey := by
  exact ⟨⟨fun e => journeyCase.2 (e ▸ optical.1),journeyCase.1⟩,fun h => journeyCase.2 (classRule _ h)⟩

/-- ST I. 53.3, ad 3 Two readings of the last objection. -/
theorem successive_discrete_dates_have_no_intermediate_date_while_a_continuous_change_still_crosses_its_middle
    (n : Nat)
    (path : Real → Real)
    (start finish target : Real)
    (ordered : start ≤ finish)
    (continuous : ContinuousOn path (Set.Icc start finish))
    (between : path start < target ∧ target < path finish)
    : ¬ (∃ k : Nat, n < k ∧ k < n + 1) ∧ (∃ t, start < t ∧ t < finish ∧ path t = target) := by
  exact ⟨by omega,Aquinas.Supplement.a_continuous_bodily_trajectory_reaches_each_strictly_intermediate_position_at_an_interior_time path start finish target ordered continuous between⟩

end Aquinas.Prima
