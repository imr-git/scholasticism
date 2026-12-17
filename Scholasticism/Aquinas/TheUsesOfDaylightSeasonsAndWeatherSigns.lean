import Scholasticism.Aquinas.TheDaysOfAdorningAndTheDelayedNamingOfTheLuminaries

namespace Aquinas.Prima

/-- ST I. 70.2, arg. 1 What Jeremiah prohibits. -/
theorem the_prohibition_of_fearing_omens_reaches_every_celestial_sign_only_if_every_sign_calls_for_that_fear
    (Kind : Type)
    (sign : Kind)
    (madeAsSign requiresFear : Kind → Prop)
    (prophecy : ¬ requiresFear sign)
    (reading : ∀ s, madeAsSign s → requiresFear s)
    : ¬ madeAsSign sign ∧ (madeAsSign sign → ¬ (∀ s, madeAsSign s → requiresFear s)) := by
  exact ⟨fun h => prophecy (reading _ h),fun h all => prophecy (all _ h)⟩

/-- ST I. 70.2, arg. 2 Cause and sign. -/
theorem a_causal_luminary_is_excluded_from_the_class_of_signs_only_by_a_disjointness_premise
    (Kind : Type)
    (luminary change : Kind)
    (causes signifies : Kind → Kind → Prop)
    (effect : causes luminary change)
    (division : ∀ x y, causes x y → ¬ signifies x y)
    : ¬ signifies luminary change ∧ (signifies luminary change → ¬ (∀ x y, causes x y → ¬ signifies x y)) := by
  exact ⟨division _ _ effect,fun h all => all _ _ effect h⟩

/-- ST I. 70.2, arg. 3 The earlier distinction of days. -/
theorem the_day_one_distinction_rules_out_a_later_star_as_the_original_marker_of_that_very_distinction
    (Kind : Type)
    (light sun : Kind)
    (formed : Kind → Nat)
    (solarMark dayDistinguished : Nat → Prop)
    (sequence : formed light < formed sun)
    (requiresSun : ∀ t, solarMark t → formed sun ≤ t)
    (initial : dayDistinguished (formed light))
    : (light ≠ sun ∧ ¬ solarMark (formed light)) ∧ ¬ (∀ t, dayDistinguished t → solarMark t) := by
  have h := Lombard.stellar_signs_dating_from_the_fourth_day_cannot_mark_the_earlier_first_light light sun formed solarMark sequence requiresSun
  exact ⟨h,fun all => h.2 (all _ initial)⟩

/-- ST I. 70.2, arg. 4 What is the end of illumination?. -/
theorem taking_the_earth_as_the_complete_end_of_a_more_noble_luminary_conflicts_with_the_objectors_order_of_ends
    (Kind : Type)
    (earth light : Kind)
    (rank : Kind → Nat)
    (completeEnd : Kind → Kind → Prop)
    (nobility : rank earth < rank light)
    (order : ∀ x y, completeEnd x y → rank x ≤ rank y)
    : ¬ completeEnd light earth ∧ earth ≠ light := by
  exact ⟨fun h => (Nat.not_le_of_lt nobility) (order _ _ h),fun e => (Nat.ne_of_lt nobility) (congrArg rank e)⟩

/-- ST I. 70.2, arg. 5 The first day in a lunar count. -/
theorem the_first_lunar_phase_is_a_counterexample_to_governing_the_entire_night_at_every_phase
    (Kind : Type)
    (first : Kind)
    (entireNight : Kind → Prop)
    (office : Prop)
    (observed : ¬ entireNight first)
    (uniform : office → (∀ p, entireNight p))
    : ¬ office ∧ ¬ (∀ p, entireNight p) := by
  exact ⟨fun h => observed (uniform h _),fun all => observed (all _)⟩

/-- ST I. 70.2, s. c. Two assigned offices. -/
theorem the_text_assigns_the_lights_both_to_illumination_and_to_marking_times
    (Kind : Type)
    (light : Kind)
    (illumines marksTimes : Kind → Prop)
    (textual : illumines light ∧ marksTimes light)
    : (∃ x, illumines x ∧ marksTimes x) ∧ ¬ (∀ x, illumines x → ¬ marksTimes x) := by
  exact ⟨⟨_,textual⟩,fun all => all _ textual.1 textual.2⟩

/-- ST I. 70.2, co. The selection in Deuteronomy. -/
theorem moses_can_select_human_service_from_the_ends_of_a_created_light_without_exhausting_its_ends
    (Kind : Type)
    (service glory : Kind)
    (endOfLight namedHere : Kind → Prop)
    (selected : namedHere service ∧ endOfLight service)
    (ultimate : endOfLight glory ∧ ¬ namedHere glory)
    : (service ≠ glory ∧ endOfLight glory) ∧ ¬ (∀ x, endOfLight x → namedHere x) := by
  exact ⟨⟨fun e => ultimate.2 (e ▸ selected.1),ultimate.1⟩,fun all => ultimate.2 (all _ ultimate.1)⟩

/-- ST I. 70.2, co. Sight, seasonal succession, and an occasion to act. -/
theorem a_weather_sign_can_guide_the_timing_of_a_work_without_performing_the_work_for_the_person
    (Person Kind : Type)
    (light : Person)
    (weather work : Kind)
    (marks : Person → Kind → Prop)
    (guides : Kind → Kind → Prop)
    (serves performs : Person → Kind → Prop)
    (cycle : marks light weather)
    (timing : guides weather work)
    (sign : ∀ x s w, marks x s → guides s w → serves x w)
    (action : ¬ performs light work)
    : (serves light work ∧ ¬ performs light work) ∧ ¬ (∀ x w, serves x w → performs x w) := by
  have h := lights_signify_seasons_and_serve_human_action Person Kind light weather work marks guides serves cycle timing sign
  exact ⟨⟨h,action⟩,fun all => action (all _ _ h)⟩

/-- ST I. 70.2, ad 1 The boundary of a celestial sign. -/
theorem two_choices_under_the_same_celestial_configuration_preclude_a_forecast_of_every_free_choice_from_configuration_alone
    (Kind Person : Type)
    (act refrain : Kind)
    (configuration : Kind → Person)
    (chosen : Kind → Prop)
    (sameSky : configuration act = configuration refrain)
    (alternatives : chosen act ∧ ¬ chosen refrain)
    : ¬ (∃ forecast : Person → Prop, ∀ s, chosen s ↔ forecast (configuration s)) := by
  rintro ⟨forecast,h⟩
  exact alternatives.2 ((h _).2 (sameSky ▸ (h _).1 alternatives.1))

/-- ST I. 70.2, ad 2 Inferring from cause to hidden effect. -/
theorem an_observable_cause_can_supply_evidence_for_its_unobserved_effect
    (Kind : Type)
    (light change : Kind)
    (observed : Kind → Prop)
    (causes entails signOf : Kind → Kind → Prop)
    (visible : observed light)
    (causal : causes light change)
    (regular : ∀ x y, causes x y → entails x y)
    (warrant : ∀ x y, observed x → entails x y → signOf x y)
    : (causes light change ∧ signOf light change) ∧ ¬ (∀ x y, causes x y → ¬ signOf x y) := by
  have h := warrant _ _ visible (regular _ _ causal)
  exact ⟨⟨causal,h⟩,fun all => all _ _ causal h⟩

/-- ST I. 70.2, ad 3 Two temporal distinctions. -/
theorem a_common_day_and_night_cycle_can_precede_the_particular_differences_between_hotter_and_colder_days
    (Kind : Type)
    (earlier later : Kind)
    (common special : Kind → Prop)
    (first : common earlier ∧ ¬ special earlier)
    (fourth : common later ∧ special later)
    : (earlier ≠ later ∧ common earlier ∧ special later) ∧ ¬ (∀ t, common t → special t) := by
  exact ⟨⟨fun e => first.2 (e.symm ▸ fourth.2),first.1,fourth.2⟩,fun all => first.2 (all _ first.1)⟩

/-- ST I. 70.2, ad 4 Human benefit and the whole. -/
theorem a_more_noble_part_can_serve_a_lesser_part_when_the_integrity_of_the_whole_is_the_end
    (earth light person whole : Nat)
    (supportsLesser : Prop)
    (parts : earth < light ∧ light < person)
    (order : light < whole)
    (service : supportsLesser)
    : (earth < person ∧ earth < whole ∧ supportsLesser) ∧ ¬ (supportsLesser → light ≤ earth) := by
  exact ⟨⟨Nat.lt_trans parts.1 parts.2,Nat.lt_trans parts.1 order,service⟩,fun h => (Nat.not_le_of_lt parts.1) (h service)⟩

/-- ST I. 70.2, ad 5 Office and initial phase. -/
theorem the_office_of_governing_the_night_may_be_exercised_at_full_moon_although_it_is_not_exercised_through_every_night
    (Kind : Type)
    (full crescent : Kind)
    (nightRule : Kind → Prop)
    (phases : nightRule full ∧ ¬ nightRule crescent)
    : (∃ p, nightRule p) ∧ (¬ (∀ p, nightRule p) ∧ full ≠ crescent) := by
  exact ⟨⟨_,phases.1⟩,fun all => phases.2 (all _),fun e => phases.2 (e ▸ phases.1)⟩

/-- ST I. 70.2, ad 5 Augustine on the two possible beginnings. -/
theorem an_incomplete_illumination_visible_from_earth_does_not_require_an_incomplete_lunar_substance
    (Kind : Type)
    (young full : Kind)
    (visible integrity : Kind → Nat)
    (phase : visible young < visible full)
    (body : integrity young = integrity full)
    : (young ≠ full ∧ integrity young = integrity full) ∧ ¬ (∀ x y, visible x < visible y → integrity x < integrity y) := by
  exact ⟨⟨fun e => (Nat.ne_of_lt phase) (congrArg visible e),body⟩,fun h => (Nat.ne_of_lt (h _ _ phase)) body⟩

end Aquinas.Prima
