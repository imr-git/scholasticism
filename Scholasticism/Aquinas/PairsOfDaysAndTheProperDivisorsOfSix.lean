import Scholasticism.Aquinas.TheBlessingOfPropagationAndTheSanctificationOfRest

namespace Aquinas.Prima

/-- ST I. 74.1, arg. 1 Kinds of work and number of days. -/
theorem equal_reasons_for_distinguishing_creative_works_require_an_additional_day_only_under_an_injective_assignment
    (Kind : Type)
    (creation distinction adornment : Kind)
    (day : Kind → Nat)
    (works : creation ≠ distinction ∧ creation ≠ adornment)
    (separation : ∀ x y, day x = day y → x = y)
    : day creation ≠ day distinction ∧ day creation ≠ day adornment := by
  exact ⟨fun h => works.1 (separation _ _ h),fun h => works.2 (separation _ _ h)⟩

/-- ST I. 74.1, arg. 2 The unnamed elements. -/
theorem a_separate_day_for_every_nobler_element_would_extend_the_days_of_water_and_earth_to_air_and_fire
    (Kind : Type)
    (earth water air fire : Kind)
    (rank : Kind → Nat)
    (ownDay : Kind → Prop)
    (named : ownDay earth ∧ ownDay water)
    (superior : rank earth < rank air ∧ rank water < rank fire)
    (ascent : ∀ x y, ownDay x → rank x < rank y → ownDay y)
    : ownDay air ∧ ownDay fire := by
  exact ⟨ascent _ _ named.1 superior.1,ascent _ _ named.2 superior.2⟩

/-- ST I. 74.1, arg. 3 Distance between kinds. -/
theorem the_differences_among_birds_fish_land_animals_and_humans_do_not_by_themselves_supply_the_rule_for_assigning_separate_days
    (Kind : Type)
    (bird fish beast : Kind)
    (distance : Kind → Kind → Nat)
    (day : Kind → Nat)
    (comparison : distance bird beast ≤ distance bird fish)
    (distinctDates : day bird ≠ day beast)
    (sharedDay : day bird = day fish)
    : ¬ (∀ x y v w, day x ≠ day y → distance x y ≤ distance v w → day v ≠ day w) := by
  intro rule
  exact rule _ _ _ _ distinctDates comparison sharedDay

/-- ST I. 74.1, s. c. 1 An objection from excess in the other direction. -/
theorem the_first_day_light_and_the_fourth_day_luminary_collapse_to_a_single_date_if_light_is_the_original_proper_accident_of_that_very_new_subject
    (lightDate bodyDate : Nat)
    (properCoOrigin : Prop)
    (first : lightDate = 1)
    (fourth : bodyDate = 4)
    (concomitance : properCoOrigin → lightDate = bodyDate)
    : lightDate ≠ bodyDate ∧ ¬ properCoOrigin := by
  have n : lightDate ≠ bodyDate := by omega
  exact ⟨n,fun h => n (concomitance h)⟩

/-- ST I. 74.1, s. c. 2 Why count the seventh?. -/
theorem a_day_with_no_new_institution_would_be_excluded_if_new_institution_were_the_only_ground_for_counting_days
    (Kind : Type)
    (seventh : Kind)
    (numbered institution : Kind → Prop)
    (rest : ¬ institution seventh)
    (test : ∀ d, numbered d → institution d)
    : ¬ numbered seventh ∧ (numbered seventh → ¬ (∀ d, numbered d → institution d)) := by
  exact ⟨fun h => rest (test _ h),fun h all => rest (all _ h)⟩

/-- ST I. 74.1, co. Three corresponding pairs. -/
theorem the_three_distinctions_match_the_three_works_of_adornment_by_region_across_an_interval_of_three_days
    (Kind : Type)
    (heaven water earth : Kind)
    (distinguished furnished : Kind → Nat)
    (matching : Nat → Nat)
    (law : ∀ r, matching (distinguished r) = furnished r)
    (d1 : distinguished heaven = 1)
    (d2 : distinguished water = 2)
    (d3 : distinguished earth = 3)
    (f4 : furnished heaven = 4)
    (f5 : furnished water = 5)
    (f6 : furnished earth = 6)
    : matching 1 = 1 + 3 ∧ matching 2 = 2 + 3 ∧ matching 3 = 3 + 3 := by
  exact three_regions_pair_the_works_of_distinction_and_adornment Kind Nat heaven water earth 1 2 3 4 5 6 distinguished furnished matching law d1 d2 d3 f4 f5 f6

/-- ST I. 74.1, co. Why six is called perfect. -/
theorem the_positive_proper_divisors_of_six_are_one_two_and_three_and_their_sum_is_six

    : ((List.range 6).filter (fun d => 0 < d && 6 % d == 0)) = [1, 2, 3] ∧ ((List.range 6).filter (fun d => 0 < d && 6 % d == 0)).sum = 6 := by decide

/-- ST I. 74.1, co. Where Augustine divides differently. -/
theorem the_one_two_three_partition_assigns_distinct_subjects_to_the_works_even_when_the_overall_week_is_shared
    (Kind : Type)
    (augustine other : Kind)
    (spiritualFirst threeAdornments : Kind → Prop)
    (aug : spiritualFirst augustine ∧ threeAdornments augustine)
    (temporal : ¬ spiritualFirst other ∧ threeAdornments other)
    : (threeAdornments augustine ∧ threeAdornments other ∧ augustine ≠ other) ∧ ¬ (∀ r, threeAdornments r → spiritualFirst r) := by
  exact ⟨⟨aug.2,temporal.2,fun e => temporal.1 (e ▸ aug.1)⟩,fun all => temporal.1 (all _ temporal.2)⟩

/-- ST I. 74.1, ad 1 Creation before or at the beginning of days. -/
theorem a_temporally_measured_change_and_the_instant_of_initial_production_need_not_require_equal_intervals
    (beginning changeStart changeEnd : Nat)
    (interval : changeStart < changeEnd)
    : (beginning - beginning = 0 ∧ 0 < changeEnd - changeStart) ∧ beginning - beginning ≠ changeEnd - changeStart := by omega

/-- ST I. 74.1, ad 2 Grouping the invisible elements. -/
theorem several_elements_can_be_included_under_one_visible_region_without_each_having_a_separate_name
    (Kind : Type)
    (water lowerAir : Kind)
    (included named : Kind → Prop)
    (aquatic : included water ∧ named water)
    (air : included lowerAir ∧ ¬ named lowerAir)
    : (included water ∧ included lowerAir ∧ water ≠ lowerAir) ∧ ¬ (∀ e, included e → named e) := by
  exact ⟨⟨aquatic.1,air.1,fun e => air.2 (e ▸ aquatic.2)⟩,fun all => air.2 (all _ air.1)⟩

/-- ST I. 74.1, ad 3 The ordering principle for the animals. -/
theorem grouping_animals_by_the_region_they_adorn_can_assign_a_common_day_to_animals_of_different_kinds
    (Person Kind : Type)
    (bird fish : Person)
    (region species : Person → Kind)
    (day : Kind → Nat)
    (common : region bird = region fish)
    (kinds : species bird ≠ species fish)
    : (day (region bird) = day (region fish) ∧ species bird ≠ species fish) ∧ ¬ (∀ x y, day (region x) = day (region y) → species x = species y) := by
  have d := congrArg day common
  exact ⟨⟨d,kinds⟩,fun all => kinds (all _ _ d)⟩

/-- ST I. 74.1, ad 4 The reply to the first contrary argument. -/
theorem a_later_formation_of_a_luminary_can_be_counted_without_a_second_substantial_origin_for_its_light_bearer
    (Kind Person : Type)
    (first fourth : Kind)
    (bearer : Kind → Person)
    (general determinate : Kind → Prop)
    (same : bearer first = bearer fourth)
    (initial : general first ∧ ¬ determinate first)
    (later : general fourth ∧ determinate fourth)
    : (bearer first = bearer fourth ∧ first ≠ fourth) ∧ (general first ∧ determinate fourth) ∧ ¬ (∀ t, general t → determinate t) := by
  have h := the_same_source_can_illuminate_generally_before_receiving_the_determinate_power_used_to_count_the_fourth_day Kind Person first fourth bearer general determinate same initial later
  exact ⟨⟨same,h.1.2.2⟩,⟨initial.1,later.2⟩,h.2⟩

/-- ST I. 74.1, ad 5 The reply to the second contrary argument. -/
theorem cessation_can_distinguish_a_seventh_state_without_any_new_kind_being_instituted_in_it
    (Kind : Type)
    (sixth seventh : Kind)
    (adding : Kind → Prop)
    (works : adding sixth)
    (rest : ¬ adding seventh)
    : (sixth ≠ seventh ∧ ¬ adding seventh) ∧ ¬ (∀ t, t ≠ sixth → adding t) := by
  have n := fun (e : sixth = seventh) => rest (e ▸ works)
  exact ⟨⟨n,rest⟩,fun all => rest (all _ (fun e => n e.symm))⟩

end Aquinas.Prima
