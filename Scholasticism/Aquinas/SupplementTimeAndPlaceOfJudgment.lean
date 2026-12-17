import Scholasticism.Aquinas.SupplementTwoJudgments

namespace Aquinas.Supplement

/-- ST Suppl. 88.3, arg. 1 Daniel’s weeks and an analogy of expectation. -/
theorem an_announced_time_for_the_first_advent_predicts_the_second_only_if_the_two_share_a_timing_rule
    (Kind : Type)
    (first last : Kind)
    (expected dateKnown : Kind → Prop)
    (expectation : expected first ∧ expected last)
    (daniel : dateKnown first)
    (parity : ∀ x y, expected x → expected y → dateKnown x → dateKnown y)
    : dateKnown last := parity _ _ expectation.1 expectation.2 daniel

/-- ST Suppl. 88.3, arg. 2 What follows from a sign?. -/
theorem scriptural_signs_fix_a_date_only_when_they_identify_a_unique_compatible_time
    (Kind : Type)
    (sign : Kind)
    (proposed : Nat)
    (fits : Kind → Nat → Prop)
    (appears : fits sign proposed)
    (uniqueDate : ∀ x y, fits sign x → fits sign y → x = y)
    : ∀ other, fits sign other → other = proposed := fun other h => uniqueDate other proposed h appears

/-- ST Suppl. 88.3, arg. 3 The last hour. -/
theorem elapsed_time_gives_a_bound_on_the_remaining_wait_only_when_the_last_age_has_an_upper_duration
    (elapsed remaining limit short : Nat)
    (upperBound : elapsed + remaining ≤ limit)
    (late : limit ≤ elapsed + short)
    : remaining ≤ short := by omega

/-- ST Suppl. 88.3, arg. 4 Augustine’s letter to Hesychius. -/
theorem an_unknown_personal_death_can_preserve_a_reason_for_readiness_even_when_a_common_date_is_known
    (firstDeath secondDeath commonDate : Nat)
    (options : firstDeath < secondDeath)
    (beforeLast : secondDeath ≤ commonDate)
    : firstDeath ≤ commonDate ∧ firstDeath ≠ secondDeath := ⟨Nat.le_trans (Nat.le_of_lt options) beforeLast,Nat.ne_of_lt options⟩

/-- ST Suppl. 88.3, s. c. 1 The Son and knowledge of the hour. -/
theorem the_transmitted_interpretation_of_mark_distinguishes_having_knowledge_from_revealing_it_to_others
    (Person : Type)
    (son disciple : Person)
    (knows : Person → Prop)
    (reveals : Person → Person → Prop)
    (knowledge : knows son)
    (reserve : ¬ reveals son disciple)
    : ¬ (∀ p q, knows p → reveals p q) := fun h => reserve (h son disciple knowledge)

/-- ST Suppl. 88.3, s. c. 2 The thief at night. -/
theorem coming_as_a_thief_is_compatible_with_occurrence_and_failure_of_advance_warning_to_the_observer
    (Kind : Type)
    (day : Kind)
    (foretold unsuspected occurs : Kind → Prop)
    (image : unsuspected day ∧ occurs day)
    (sense : ∀ d, unsuspected d → ¬ foretold d)
    : occurs day ∧ ¬ foretold day := ⟨image.2,sense _ image.1⟩

/-- ST Suppl. 88.3, co. Knowledge reserved to the Father. -/
theorem exclusive_divine_causation_and_the_reserve_of_revelation_together_exclude_two_creaturely_routes_to_an_exact_date
    (Person : Type)
    (fromCause revealed knowsExact : Person → Prop)
    (createdDeterminer : Prop)
    (exclusive : ¬ createdDeterminer)
    (naturalRoute : ∀ p, fromCause p → createdDeterminer)
    (reserved : ∀ p, ¬ revealed p)
    (routes : ∀ p, knowsExact p → fromCause p ∨ revealed p)
    : ∀ p, ¬ knowsExact p := fun p h => (routes p h).elim (fun x => exclusive (naturalRoute p x)) (reserved p)

/-- ST Suppl. 88.3, ad 1 Recognizing what appears openly. -/
theorem the_difference_between_a_hidden_and_a_public_advent_explains_why_prior_dating_need_not_match
    (Kind : Type)
    (incarnation advent : Kind)
    (manifest dated : Kind → Prop)
    (first : ¬ manifest incarnation ∧ dated incarnation)
    (second : manifest advent ∧ ¬ dated advent)
    : (∃ e, ¬ manifest e ∧ dated e) ∧ (∃ e, manifest e ∧ ¬ dated e) := public_manifestation_is_compatible_with_a_hidden_date_and_a_hidden_appearance_with_prior_prophetic_notice Kind incarnation advent manifest dated first second

/-- ST Suppl. 88.3, ad 2 Augustine’s three reference situations. -/
theorem recurrent_perils_and_more_than_one_historical_reference_prevent_a_sign_from_selecting_one_date
    (Kind : Type)
    (sign apostolic future : Kind)
    (fits : Kind → Kind → Prop)
    (warns : Kind → Prop)
    (warning : warns sign)
    (occurrences : fits sign apostolic ∧ fits sign future)
    (difference : apostolic ≠ future)
    : warns sign ∧ ¬ (∀ x y, fits sign x → fits sign y → x = y) := a_warning_interpretable_in_several_historical_settings_does_not_supply_a_unique_date_for_final_judgment Kind sign apostolic future fits warns warning occurrences difference

/-- ST Suppl. 88.3, ad 3 Last as an ordinal term. -/
theorem a_last_age_can_have_arbitrarily_different_remaining_durations_at_the_same_elapsed_time
    (elapsed : Nat)
    : ∀ upper : Nat, ∃ finish : Nat, elapsed + upper < finish := fun upper => ⟨elapsed + upper + 1,Nat.lt_succ_self _⟩

/-- ST Suppl. 88.3, ad 4 The person and the household. -/
theorem depending_on_two_possible_deadlines_can_change_the_personal_horizon_and_the_horizon_of_a_longer_lived_community
    (earlyJudgment death communityEnd : Nat)
    (earlier : earlyJudgment < death)
    (continues : death < communityEnd)
    : min earlyJudgment death = earlyJudgment ∧ earlyJudgment < death ∧ death < communityEnd := ⟨min_eq_left (Nat.le_of_lt earlier),earlier,continues⟩

/-- ST Suppl. 88.4, arg. 1 Crowd and site. -/
theorem a_fixed_capacity_of_the_valley_excludes_a_terrestrial_assembly_only_under_the_proposed_ground_requirement
    (judged groundCapacity : Nat)
    (assembly : Prop)
    (overfull : groundCapacity < judged)
    (groundRule : assembly → judged ≤ groundCapacity)
    : ¬ assembly := fun h => (Nat.not_le_of_lt overfull) (groundRule h)

/-- ST Suppl. 88.4, arg. 2 Praetorium and Golgotha. -/
theorem the_place_of_an_unjust_sentence_fixes_a_future_court_only_if_authority_retains_the_site_of_its_merit
    (Kind : Type)
    (praetorium golgotha : Kind)
    (unjustTrial fitCourt : Kind → Prop)
    (sites : unjustTrial praetorium ∧ unjustTrial golgotha)
    (transfer : ∀ p, unjustTrial p → fitCourt p)
    : fitCourt praetorium ∧ fitCourt golgotha := ⟨transfer _ sites.1,transfer _ sites.2⟩

/-- ST Suppl. 88.4, arg. 3 The objection from ordinary cloud formation. -/
theorem the_absence_of_evaporation_excludes_clouds_only_if_every_cloud_requires_that_kind_of_origin
    (cloud vapour elevatedInCloud : Prop)
    (dry : ¬ vapour)
    (ordinary : cloud → vapour)
    (reading : elevatedInCloud → cloud)
    : ¬ cloud ∧ ¬ elevatedInCloud := ⟨fun h => dry (ordinary h),fun h => dry (ordinary (reading h))⟩

/-- ST Suppl. 88.4, s. c. 1 Joel’s gathering of the nations. -/
theorem joels_named_valley_is_a_positive_textual_witness_to_the_site_of_a_common_judgment
    (Kind : Type)
    (valley : Kind)
    (gathersNations judgedThere : Kind → Prop)
    (joel : gathersNations valley ∧ judgedThere valley)
    : ∃ s, gathersNations s ∧ judgedThere s := ⟨valley,joel⟩

/-- ST Suppl. 88.4, s. c. 2 Acts and geographical proximity. -/
theorem a_parallel_in_place_between_ascent_and_return_points_to_the_region_of_the_mount
    (Kind : Type)
    (mount valley : Kind)
    (ascended returnsAt : Kind → Prop)
    (overlooks : Kind → Kind → Prop)
    (acts : ascended mount)
    (sameRegion : ∀ p, ascended p → returnsAt p)
    (proximity : overlooks mount valley)
    : ∃ p, returnsAt p ∧ overlooks p valley := ⟨mount,sameRegion _ acts,proximity⟩

/-- ST Suppl. 88.4, co. What the proposed location would display. -/
theorem a_common_place_can_serve_as_a_sign_of_identity_without_making_geographical_identity_a_proof_of_personal_identity
    (Person Kind : Type)
    (a b : Person)
    (place : Person → Kind)
    (distinct : a ≠ b)
    (common : place a = place b)
    : ¬ (∀ x y, place x = place y → x = y) := fun h => distinct (h a b common)

/-- ST Suppl. 88.4, ad 1 How far around the site?. -/
theorem admitting_the_surrounding_visible_region_changes_the_capacity_constraint_of_the_objection
    (valley around crowd : Nat)
    (overfull : valley < crowd)
    (residualFits : crowd - valley ≤ around)
    : crowd ≤ valley + around ∧ ¬ crowd ≤ valley := by omega

/-- ST Suppl. 88.4, ad 2 The condition in which the office is exercised. -/
theorem judgment_in_the_glorious_condition_gives_a_reason_to_associate_its_site_with_ascent
    (Kind : Type)
    (mount trial : Kind)
    (stateAt : Kind → Nat)
    (judicialState : Nat)
    (ascent : stateAt mount = judicialState)
    (suffering : stateAt trial ≠ judicialState)
    : stateAt mount ≠ stateAt trial := fun h => suffering (h.symm.trans ascent)

/-- ST Suppl. 88.4, ad 3 A cloud of radiance. -/
theorem radiance_described_as_cloud_supplies_a_counterexample_to_formation_from_evaporated_water
    (Kind : Type)
    (brightness : Kind)
    (calledCloud vapour : Kind → Prop)
    (reading : calledCloud brightness ∧ ¬ vapour brightness)
    : ¬ (∀ k, calledCloud k → vapour k) := fun h => reading.2 (h _ reading.1)

/-- ST Suppl. 88.4, ad 3 The alternative retained in the printed reply. -/
theorem divine_production_of_a_real_cloud_is_a_second_way_to_preserve_the_comparison_with_the_ascension
    (Kind : Type)
    (ascent returnSite : Kind)
    (divineCloud ordinaryVapour appearsInCloud : Kind → Prop)
    (acts : appearsInCloud ascent)
    (possibility : divineCloud returnSite ∧ ¬ ordinaryVapour returnSite)
    (effective : ∀ p, divineCloud p → appearsInCloud p)
    : appearsInCloud ascent ∧ appearsInCloud returnSite ∧ ¬ (∀ p, appearsInCloud p → ordinaryVapour p) := by
  have h := effective returnSite possibility.1
  exact ⟨acts,h,fun allClouds => possibility.2 (allClouds _ h)⟩

/-- ST Suppl. 88.4, ad 3 The sign of mercy in the printed continuation. -/
theorem the_clouds_refreshment_supports_a_sign_of_the_judges_mercy_under_the_printed_analogy
    (Kind : Type)
    (cloud : Kind)
    (refreshes relieves signifiesMercy : Kind → Prop)
    (physicalSign : refreshes cloud)
    (effect : ∀ k, refreshes k → relieves k)
    (interpretationRule : ∀ k, relieves k → signifiesMercy k)
    : relieves cloud ∧ signifiesMercy cloud := ⟨effect _ physicalSign,interpretationRule _ (effect _ physicalSign)⟩

end Aquinas.Supplement
