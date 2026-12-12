import Scholasticism.Aquinas.SupplementWorldAndItsUses

namespace Aquinas.Supplement

/-- ST Suppl. 91.2, arg. 1 Genesis 8.22 on seedtime and harvest. -/
theorem the_promise_of_seasons_entails_continued_motion_for_every_day_in_its_scope
    (daysOfEarth seasons moves : Nat → Prop)
    (genesis : ∀ t, daysOfEarth t → seasons t)
    (astronomy : ∀ t, seasons t → moves t)
    : ∀ t, daysOfEarth t → moves t := fun t h => astronomy t (genesis t h)

/-- ST Suppl. 91.2, arg. 2 Jeremiah’s signs of continuity. -/
theorem continuance_of_israel_implies_continuance_of_the_diurnal_order_only_with_the_reverse_direction_of_the_comparison
    (israel laws motion : Nat → Prop)
    (faithfulness : ∀ t, israel t)
    (reverseReading : ∀ t, israel t → laws t)
    (physical : ∀ t, laws t → motion t)
    : ∀ t, motion t := fun t => physical t (reverseReading t (faithfulness t))

/-- ST Suppl. 91.2, arg. 3 Signs, days and years. -/
theorem a_continuing_heaven_would_need_continual_motion_if_marking_the_seasons_were_its_only_purpose
    (persists servesCalendar moves : Prop)
    (substance : persists)
    (soleEnd : persists → servesCalendar)
    (mechanism : servesCalendar → moves)
    : moves := mechanism (soleEnd substance)

/-- ST Suppl. 91.2, arg. 4 Aristotle on participation by motion. -/
theorem preservation_of_every_substantial_perfection_would_require_motion_if_motion_were_such_a_perfection
    (Kind : Type)
    (motion : Kind)
    (substantial retained : Kind → Prop)
    (classification : substantial motion)
    (renewal : ∀ k, substantial k → retained k)
    : retained motion := renewal _ classification

/-- ST Suppl. 91.2, arg. 5 Illumination on the far side. -/
theorem a_stationary_sun_would_leave_an_unlit_region_only_if_no_other_light_were_available
    (Kind : Type)
    (remote : Kind)
    (solar intrinsic lit : Kind → Prop)
    (range : ¬ solar remote)
    (noLocalLight : ¬ intrinsic remote)
    (sources : ∀ r, lit r → solar r ∨ intrinsic r)
    : ¬ lit remote := fun h => (sources _ h).elim range noLocalLight

/-- ST Suppl. 91.2, arg. 6 Motion without weariness. -/
theorem the_absence_of_fatigue_rules_out_cessation_only_if_fatigue_is_its_only_explanation
    (stops tired naturalMotion : Prop)
    (natural : naturalMotion)
    (impassible : naturalMotion → ¬ tired)
    (onlyReason : stops → tired)
    : ¬ stops := fun h => impassible natural (onlyReason h)

/-- ST Suppl. 91.2, arg. 7 Potency and another site. -/
theorem requiring_every_available_position_to_be_actualized_would_prevent_a_final_rest_at_one_position
    (Kind : Type)
    (fixedSite other : Kind)
    (possible laterActual : Kind → Prop)
    (alternatives : fixedSite ≠ other ∧ possible other)
    (actualization : ∀ k, possible k → laterActual k)
    (rests : ∀ k, laterActual k → k = fixedSite)
    : False := alternatives.1 ((rests _ (actualization _ alternatives.2)).symm)

/-- ST Suppl. 91.2, arg. 8 East and west. -/
theorem an_exclusive_resting_place_is_inconsistent_with_assigning_two_indifferent_places_the_same_status
    (Kind : Type)
    (east west : Kind)
    (resting : Kind → Prop)
    (different : east ≠ west)
    (symmetry : resting east ↔ resting west)
    (unique : ∀ x y, resting x → resting y → x = y)
    : ¬ resting east := fun h => different (unique _ _ h (symmetry.mp h))

/-- ST Suppl. 91.2, arg. 9 Does an instant always begin a future?. -/
theorem if_every_instant_has_a_later_instant_then_no_instant_is_last
    (admitted : Nat → Prop)
    (last : Nat)
    (inTime : admitted last)
    (continuation : ∀ t, admitted t → (∃ n, admitted n ∧ t < n))
    : ¬ (∀ n, admitted n → n ≤ last) := by
  obtain ⟨n,hn,lt⟩ := continuation last inTime
  exact fun upper => (Nat.not_le_of_lt lt) (upper n hn)

/-- ST Suppl. 91.2, arg. 10 Natural in more than one sense. -/
theorem glory_preserves_motion_only_if_motion_belongs_to_the_nature_in_the_sense_that_glory_preserves
    (Kind : Type)
    (motion : Kind)
    (constitutive remains : Kind → Prop)
    (classification : constitutive motion)
    (preservation : ∀ k, constitutive k → remains k)
    : remains motion := preservation _ classification

/-- ST Suppl. 91.2, s. c. 1 Revelation 10 and the trumpet in Paul. -/
theorem the_end_of_time_announced_at_the_trumpet_excludes_the_motion_taken_to_measure_that_time
    (last : Nat)
    (timeMeasured celestialMotion : Nat → Prop)
    (oath : ¬ timeMeasured last)
    (clock : ∀ t, celestialMotion t → timeMeasured t)
    : ¬ celestialMotion last := fun h => oath (clock _ h)

/-- ST Suppl. 91.2, s. c. 2 Isaiah 60.20. -/
theorem the_suppression_of_setting_and_waning_excludes_the_celestial_circuit_under_the_stated_necessity
    (moves sets wanes : Prop)
    (isaiah : ¬ sets ∧ ¬ wanes)
    (circuit : moves → sets ∨ wanes)
    : ¬ moves := fun h => (circuit h).elim isaiah.1 isaiah.2

/-- ST Suppl. 91.2, s. c. 3 Generation and the number of the elect. -/
theorem the_end_of_generation_yields_cessation_of_its_cosmological_instrument_under_a_purpose_limited_rule
    (complete continuedGeneration continuedMotion : Prop)
    (number : complete)
    (endGeneration : complete → ¬ continuedGeneration)
    (limitedOffice : continuedMotion → continuedGeneration)
    : ¬ continuedMotion := fun h => endGeneration number (limitedOffice h)

/-- ST Suppl. 91.2, s. c. 4 A goal assumed to follow motion. -/
theorem a_motion_that_stops_upon_attainment_either_stops_or_never_attains_under_the_proposed_dilemma
    (achieves rests : Prop)
    (terminates : achieves → rests)
    : ¬ achieves ∨ rests := Classical.em achieves |>.elim (fun h => Or.inr (terminates h)) Or.inl

/-- ST Suppl. 91.2, s. c. 5 Is rest nobler than motion?. -/
theorem the_comparison_from_lower_bodies_to_nobler_ones_requires_a_common_ranking_of_rest
    (Kind : Type)
    (lower upper : Kind)
    (rank : Kind → Nat)
    (reachesRest : Kind → Prop)
    (ordinary : reachesRest lower)
    (superiority : rank lower < rank upper)
    (transfer : ∀ x y, rank x < rank y → reachesRest x → reachesRest y)
    : reachesRest upper := transfer _ _ superiority ordinary

/-- ST Suppl. 91.2, co. The three positions. -/
theorem the_completion_of_the_end_of_generation_can_end_celestial_motion_without_a_natural_resting_place
    (bodyMoves endReached naturalStop naturalRestingPlace directedStop : Prop)
    (complete : endReached)
    (willEndsService : endReached → directedStop)
    (effect : directedStop → ¬ bodyMoves)
    (wantedPlace : naturalStop → naturalRestingPlace)
    (noPlace : ¬ naturalRestingPlace)
    : ¬ bodyMoves ∧ ¬ naturalStop := ⟨effect (willEndsService complete),fun h => noPlace (wantedPlace h)⟩

/-- ST Suppl. 91.2, co. The natural-place argument. -/
theorem equal_natural_access_to_and_departure_from_east_conflict_with_its_being_the_terminating_natural_place
    (Kind : Type)
    (east : Kind)
    (naturalTerm departsByNature forcedDeparture : Kind → Prop)
    (orbit : departsByNature east ∧ ¬ forcedDeparture east)
    (restCriterion : ∀ k, naturalTerm k → departsByNature k → forcedDeparture k)
    : ¬ naturalTerm east := fun h => orbit.2 (restCriterion _ h orbit.1)

/-- ST Suppl. 91.2, ad 1 The class of days in Genesis. -/
theorem a_promise_for_days_of_sowing_yields_no_obligation_of_motion_outside_that_condition

    : (∀ n : Nat, n = 0 → n < 1) ∧ (∃ n : Nat, n ≠ 0 ∧ ¬ n < 1) := ⟨fun _ h => h ▸ Nat.zero_lt_succ 0,⟨1,by decide,by decide⟩⟩

/-- ST Suppl. 91.2, ad 2 The days of Israel’s continuance. -/
theorem the_laws_governing_alternating_days_need_not_apply_at_a_stage_without_alternation
    (last : Nat)
    (laws alternation israel : Nat → Prop)
    (presentLaws : ∀ n, laws n → alternation n)
    (after : ¬ alternation last ∧ israel last)
    : israel last ∧ ¬ laws last := ⟨after.2,fun h => after.1 (presentLaws _ h)⟩

/-- ST Suppl. 91.2, ad 3 Deuteronomy and Genesis describe different ends. -/
theorem the_earlier_distinction_of_manifestation_from_activity_allows_a_heavenly_body_to_serve_without_keeping_a_calendar
    (Kind : Type)
    (light : Kind)
    (manifests keepsCalendar : Kind → Prop)
    (futureOffice : manifests light ∧ ¬ keepsCalendar light)
    : ¬ (∀ k, manifests k → keepsCalendar k) := manifesting_a_capacity_can_give_an_organ_a_role_when_its_familiar_activity_is_absent _ _ _ _ futureOffice

/-- ST Suppl. 91.2, ad 4 Participation by causing generation. -/
theorem losing_a_causal_activity_does_not_remove_a_perfection_of_the_substance_when_the_two_have_different_extensions
    (Kind : Type)
    (motion : Kind)
    (substance possessed : Kind → Prop)
    (retention : ∀ k, substance k → possessed k)
    (cessation : ¬ possessed motion)
    : ¬ substance motion ∧ (∀ k, substance k → possessed k) := ⟨fun h => cessation (retention _ h),retention⟩

/-- ST Suppl. 91.2, ad 5 Two sources of illumination. -/
theorem intrinsic_light_of_the_elements_supplies_a_lit_region_outside_the_suns_range
    (Kind : Type)
    (region : Kind)
    (intrinsic solar lit : Kind → Prop)
    (gift : ∀ k, intrinsic k)
    (effective : ∀ k, intrinsic k → lit k)
    (range : ¬ solar region)
    : ∃ k, lit k ∧ ¬ solar k := ⟨region,effective _ (gift _),range⟩

/-- ST Suppl. 91.2, ad 6 The groaning of creation. -/
theorem labor_as_waiting_for_an_end_can_cease_without_prior_fatigue
    (early late : Nat)
    (attained labor fatigue : Nat → Prop)
    (earlyState : ¬ attained early ∧ ¬ fatigue early)
    (lateState : attained late)
    (reading : ∀ n, labor n ↔ ¬ attained n)
    : (labor early ∧ ¬ fatigue early) ∧ ¬ labor late := ⟨⟨(reading _).mpr earlyState.1,earlyState.2⟩,fun h => (reading _).mp h lateState⟩

/-- ST Suppl. 91.2, ad 7 The example of the builder. -/
theorem a_builder_can_exercise_a_power_with_one_house_while_another_possible_house_is_never_built
    (Kind : Type)
    (first second : Kind)
    (possible built : Kind → Prop)
    (plans : possible first ∧ possible second)
    (executed : built first ∧ ¬ built second)
    : (∃ k, possible k ∧ built k) ∧ ¬ (∀ k, possible k → built k) := ⟨⟨first,plans.1,executed.1⟩,fun h => executed.2 (h _ plans.2)⟩

/-- ST Suppl. 91.2, ad 8 Relative suitability of east and west. -/
theorem positions_equally_suitable_to_a_body_can_differ_with_respect_to_the_people_served
    (Kind : Type)
    (east west : Kind)
    (intrinsic benefit : Kind → Nat)
    (equalSite : intrinsic east = intrinsic west)
    (relative : benefit west < benefit east)
    : intrinsic east = intrinsic west ∧ east ≠ west := ⟨equalSite,fun h => (Nat.lt_irrefl _) (h ▸ relative)⟩

/-- ST Suppl. 91.2, ad 8 The proposed thirty-six-thousand-year cycle. -/
theorem a_periodic_return_constrains_candidate_dates_without_selecting_which_revolution_is_final
    (period : Nat)
    (positive : 0 < period)
    : period < period + period ∧ period ∣ period ∧ period ∣ period + period := ⟨by omega,dvd_refl _,dvd_add (dvd_refl _) (dvd_refl _)⟩

/-- ST Suppl. 91.2, ad 8 Why a period supplies no latest possible return. -/
theorem the_earlier_unbounded_wait_construction_supplies_admissible_periodic_candidates_beyond_any_proposed_cutoff
    (cutoff : Nat)
    : ∃ cycle : Nat, cutoff < 36000 * cycle := by
  obtain ⟨cycle, bound⟩ := a_last_age_can_have_arbitrarily_different_remaining_durations_at_the_same_elapsed_time cutoff 0
  exact ⟨cycle,by omega⟩

/-- ST Suppl. 91.2, ad 9 The end of time and an interior now. -/
theorem an_interior_instant_of_a_finite_clock_has_a_successor_but_its_endpoint_has_none_within_that_clock
    (last : Nat)
    : (∀ t, t < last → (∃ later, t < later ∧ later ≤ last)) ∧ ¬ (∃ later, last < later ∧ later ≤ last) := ⟨fun t h => ⟨t+1,Nat.lt_succ_self _,h⟩,fun ⟨_,h,le⟩ => (Nat.not_le_of_lt h) le⟩

/-- ST Suppl. 91.2, ad 10 The sense in which motion is natural. -/
theorem an_externally_moved_body_can_retain_receptivity_after_its_motion_ceases
    (Kind : Type)
    (body mover : Kind)
    (receptive acts moves : Kind → Prop)
    (constitution : receptive body)
    (activeCondition : moves body → acts mover)
    (cessation : ¬ acts mover)
    : receptive body ∧ ¬ moves body := ⟨constitution,fun h => cessation (activeCondition h)⟩

/-- ST Suppl. 91.2, ad 11 A consequent end and a concomitant end. -/
theorem a_goal_achieved_during_an_operation_does_not_require_that_operation_to_end_upon_its_attainment
    (Kind : Type)
    (action : Kind)
    (operates attained : Kind → Prop)
    (exercise : operates action)
    (concomitant : ∀ k, operates k → attained k)
    : ¬ (∀ k, attained k → ¬ operates k) := fun h => h _ (concomitant _ exercise) exercise

/-- ST Suppl. 91.2, ad 12 Why the comparison from lower bodies fails. -/
theorem immobility_at_both_extremes_of_a_hierarchy_does_not_measure_the_nobility_of_every_intermediate_operation
    (Kind : Type)
    (earth middle god : Kind)
    (still : Kind → Prop)
    (rank : Kind → Nat)
    (range : rank earth < rank middle ∧ rank middle < rank god)
    (states : still earth ∧ ¬ still middle ∧ still god)
    : ¬ (∀ x y, still x → ¬ still y → rank y < rank x) ∧ ¬ (∀ x y, still x → ¬ still y → rank x < rank y) := ⟨fun h => (Nat.lt_asymm range.1) (h _ _ states.1 states.2.1),fun h => (Nat.lt_asymm range.2) (h _ _ states.2.2 states.2.1)⟩

end Aquinas.Supplement
