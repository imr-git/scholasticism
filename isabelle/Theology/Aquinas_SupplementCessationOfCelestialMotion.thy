theory Aquinas_SupplementCessationOfCelestialMotion
  imports Aquinas_SupplementWorldAndItsUses
begin

lemma the_promise_of_seasons_entails_continued_motion_for_every_day_in_its_scope:
  fixes daysOfEarth seasons moves :: "nat \<Rightarrow> bool"
  assumes "\<forall> t. daysOfEarth t \<longrightarrow> seasons t"
    "\<forall> t. seasons t \<longrightarrow> moves t"
  shows "\<forall> t. daysOfEarth t \<longrightarrow> moves t"
  using assms by auto

lemma continuance_of_israel_implies_continuance_of_the_diurnal_order_only_with_the_reverse_direction_of_the_comparison:
  fixes israel laws motion :: "nat \<Rightarrow> bool"
  assumes "\<forall> t. israel t"
    "\<forall> t. israel t \<longrightarrow> laws t"
    "\<forall> t. laws t \<longrightarrow> motion t"
  shows "\<forall> t. motion t"
  using assms by auto

lemma a_continuing_heaven_would_need_continual_motion_if_marking_the_seasons_were_its_only_purpose:
  fixes persists servesCalendar moves :: "bool"
  assumes "persists"
    "persists \<longrightarrow> servesCalendar"
    "servesCalendar \<longrightarrow> moves"
  shows "moves"
  using assms by auto

lemma preservation_of_every_substantial_perfection_would_require_motion_if_motion_were_such_a_perfection:
  fixes motion :: "'kind"
    and substantial retained :: "'kind \<Rightarrow> bool"
  assumes "substantial motion"
    "\<forall> k. substantial k \<longrightarrow> retained k"
  shows "retained motion"
  using assms by auto

lemma a_stationary_sun_would_leave_an_unlit_region_only_if_no_other_light_were_available:
  fixes remote :: "'kind"
    and solar intrinsic lit :: "'kind \<Rightarrow> bool"
  assumes "\<not> solar remote"
    "\<not> intrinsic remote"
    "\<forall> r. lit r \<longrightarrow> solar r \<or> intrinsic r"
  shows "\<not> lit remote"
  using assms by auto

lemma the_absence_of_fatigue_rules_out_cessation_only_if_fatigue_is_its_only_explanation:
  fixes stops tired naturalMotion :: "bool"
  assumes "naturalMotion"
    "naturalMotion \<longrightarrow> \<not> tired"
    "stops \<longrightarrow> tired"
  shows "\<not> stops"
  using assms by auto

lemma requiring_every_available_position_to_be_actualized_would_prevent_a_final_rest_at_one_position:
  fixes fixedSite other :: "'kind"
    and possible laterActual :: "'kind \<Rightarrow> bool"
  assumes "fixedSite \<noteq> other \<and> possible other"
    "\<forall> k. possible k \<longrightarrow> laterActual k"
    "\<forall> k. laterActual k \<longrightarrow> k = fixedSite"
  shows "False"
  using assms(1) assms(2)[rule_format, of other] assms(3)[rule_format, of other] by blast

lemma an_exclusive_resting_place_is_inconsistent_with_assigning_two_indifferent_places_the_same_status:
  fixes east west :: "'kind"
    and resting :: "'kind \<Rightarrow> bool"
  assumes "east \<noteq> west"
    "resting east \<longleftrightarrow> resting west"
    "\<forall> x y. resting x \<longrightarrow> resting y \<longrightarrow> x = y"
  shows "\<not> resting east"
  using assms(1,2) assms(3)[rule_format, where x=east and y=west] by blast

lemma if_every_instant_has_a_later_instant_then_no_instant_is_last:
  fixes admitted :: "nat \<Rightarrow> bool"
    and last :: "nat"
  assumes "admitted last"
    "\<forall> t. admitted t \<longrightarrow> (\<exists> n. admitted n \<and> t < n)"
  shows "\<not> (\<forall> n. admitted n \<longrightarrow> n \<le> last)"
  using assms(1) assms(2)[rule_format, of last] by (metis not_less)

lemma glory_preserves_motion_only_if_motion_belongs_to_the_nature_in_the_sense_that_glory_preserves:
  fixes motion :: "'kind"
    and constitutive remains :: "'kind \<Rightarrow> bool"
  assumes "constitutive motion"
    "\<forall> k. constitutive k \<longrightarrow> remains k"
  shows "remains motion"
  using assms by auto

lemma the_end_of_time_announced_at_the_trumpet_excludes_the_motion_taken_to_measure_that_time:
  fixes last :: "nat"
    and timeMeasured celestialMotion :: "nat \<Rightarrow> bool"
  assumes "\<not> timeMeasured last"
    "\<forall> t. celestialMotion t \<longrightarrow> timeMeasured t"
  shows "\<not> celestialMotion last"
  using assms by auto

lemma the_suppression_of_setting_and_waning_excludes_the_celestial_circuit_under_the_stated_necessity:
  fixes moves sets wanes :: "bool"
  assumes "\<not> sets \<and> \<not> wanes"
    "moves \<longrightarrow> sets \<or> wanes"
  shows "\<not> moves"
  using assms by auto

lemma the_end_of_generation_yields_cessation_of_its_cosmological_instrument_under_a_purpose_limited_rule:
  fixes complete continuedGeneration continuedMotion :: "bool"
  assumes "complete"
    "complete \<longrightarrow> \<not> continuedGeneration"
    "continuedMotion \<longrightarrow> continuedGeneration"
  shows "\<not> continuedMotion"
  using assms by auto

lemma a_motion_that_stops_upon_attainment_either_stops_or_never_attains_under_the_proposed_dilemma:
  fixes achieves rests :: "bool"
  assumes "achieves \<longrightarrow> rests"
  shows "\<not> achieves \<or> rests"
  using assms by blast

lemma the_comparison_from_lower_bodies_to_nobler_ones_requires_a_common_ranking_of_rest:
  fixes lower upper :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and reachesRest :: "'kind \<Rightarrow> bool"
  assumes "reachesRest lower"
    "rank lower < rank upper"
    "\<forall> x y. rank x < rank y \<longrightarrow> reachesRest x \<longrightarrow> reachesRest y"
  shows "reachesRest upper"
  using assms(1,2) assms(3)[rule_format, where x=lower and y=upper] by blast

lemma the_completion_of_the_end_of_generation_can_end_celestial_motion_without_a_natural_resting_place:
  fixes bodyMoves endReached naturalStop naturalRestingPlace directedStop :: "bool"
  assumes "endReached"
    "endReached \<longrightarrow> directedStop"
    "directedStop \<longrightarrow> \<not> bodyMoves"
    "naturalStop \<longrightarrow> naturalRestingPlace"
    "\<not> naturalRestingPlace"
  shows "\<not> bodyMoves \<and> \<not> naturalStop"
  using assms by blast

lemma equal_natural_access_to_and_departure_from_east_conflict_with_its_being_the_terminating_natural_place:
  fixes east :: "'kind"
    and naturalTerm departsByNature forcedDeparture :: "'kind \<Rightarrow> bool"
  assumes "departsByNature east \<and> \<not> forcedDeparture east"
    "\<forall> k. naturalTerm k \<longrightarrow> departsByNature k \<longrightarrow> forcedDeparture k"
  shows "\<not> naturalTerm east"
  using assms by auto

lemma a_promise_for_days_of_sowing_yields_no_obligation_of_motion_outside_that_condition:
  shows "(\<forall>n::nat. n = 0 \<longrightarrow> n < 1) \<and> (\<exists>n::nat. n \<noteq> 0 \<and> \<not> n < 1)"
  by (auto intro!: exI[where x=1])

lemma the_laws_governing_alternating_days_need_not_apply_at_a_stage_without_alternation:
  fixes last :: "nat"
    and laws alternation israel :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. laws n \<longrightarrow> alternation n"
    "\<not> alternation last \<and> israel last"
  shows "israel last \<and> \<not> laws last"
  using assms by auto

lemma the_earlier_distinction_of_manifestation_from_activity_allows_a_heavenly_body_to_serve_without_keeping_a_calendar:
  fixes light :: "'kind"
    and manifests keepsCalendar :: "'kind \<Rightarrow> bool"
  assumes "manifests light \<and> \<not> keepsCalendar light"
  shows "\<not> (\<forall> k. manifests k \<longrightarrow> keepsCalendar k)"
  using assms manifesting_a_capacity_can_give_an_organ_a_role_when_its_familiar_activity_is_absent by blast

lemma losing_a_causal_activity_does_not_remove_a_perfection_of_the_substance_when_the_two_have_different_extensions:
  fixes motion :: "'kind"
    and substance possessed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. substance k \<longrightarrow> possessed k"
    "\<not> possessed motion"
  shows "\<not> substance motion \<and> (\<forall> k. substance k \<longrightarrow> possessed k)"
  using assms by auto

lemma intrinsic_light_of_the_elements_supplies_a_lit_region_outside_the_suns_range:
  fixes region :: "'kind"
    and intrinsic solar lit :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. intrinsic k"
    "\<forall> k. intrinsic k \<longrightarrow> lit k"
    "\<not> solar region"
  shows "\<exists> k. lit k \<and> \<not> solar k"
  using assms by auto

lemma labor_as_waiting_for_an_end_can_cease_without_prior_fatigue:
  fixes early late :: "nat"
    and attained labor fatigue :: "nat \<Rightarrow> bool"
  assumes "\<not> attained early \<and> \<not> fatigue early"
    "attained late"
    "\<forall> n. labor n \<longleftrightarrow> \<not> attained n"
  shows "(labor early \<and> \<not> fatigue early) \<and> \<not> labor late"
  using assms by auto

lemma a_builder_can_exercise_a_power_with_one_house_while_another_possible_house_is_never_built:
  fixes first second :: "'kind"
    and possible built :: "'kind \<Rightarrow> bool"
  assumes "possible first \<and> possible second"
    "built first \<and> \<not> built second"
  shows "(\<exists> k. possible k \<and> built k) \<and> \<not> (\<forall> k. possible k \<longrightarrow> built k)"
  using assms by auto

lemma positions_equally_suitable_to_a_body_can_differ_with_respect_to_the_people_served:
  fixes east west :: "'kind"
    and intrinsic benefit :: "'kind \<Rightarrow> nat"
  assumes "intrinsic east = intrinsic west"
    "benefit west < benefit east"
  shows "intrinsic east = intrinsic west \<and> east \<noteq> west"
  using assms by auto

lemma a_periodic_return_constrains_candidate_dates_without_selecting_which_revolution_is_final:
  fixes period :: "nat"
  assumes "0 < period"
  shows "period < period + period \<and> period dvd period \<and> period dvd period + period"
  using assms by simp

lemma the_earlier_unbounded_wait_construction_supplies_admissible_periodic_candidates_beyond_any_proposed_cutoff:
  fixes cutoff :: "nat"
  shows "\<exists>cycle::nat. cutoff < 36000 * cycle"
  proof -
    obtain cycle :: nat where bound: "cutoff + 0 < cycle" using a_last_age_can_have_arbitrarily_different_remaining_durations_at_the_same_elapsed_time[where elapsed=cutoff] by blast
    have "cutoff < 36000 * cycle" using bound by linarith
    then show ?thesis by blast
  qed

lemma an_interior_instant_of_a_finite_clock_has_a_successor_but_its_endpoint_has_none_within_that_clock:
  fixes last :: "nat"
  shows "(\<forall> t. t < last \<longrightarrow> (\<exists> later. t < later \<and> later \<le> last)) \<and> \<not> (\<exists> later. last < later \<and> later \<le> last)"
  by (metis le_refl not_less order_le_less_trans)

lemma an_externally_moved_body_can_retain_receptivity_after_its_motion_ceases:
  fixes body mover :: "'kind"
    and receptive acts moves :: "'kind \<Rightarrow> bool"
  assumes "receptive body"
    "moves body \<longrightarrow> acts mover"
    "\<not> acts mover"
  shows "receptive body \<and> \<not> moves body"
  using assms by auto

lemma a_goal_achieved_during_an_operation_does_not_require_that_operation_to_end_upon_its_attainment:
  fixes action :: "'kind"
    and operates attained :: "'kind \<Rightarrow> bool"
  assumes "operates action"
    "\<forall> k. operates k \<longrightarrow> attained k"
  shows "\<not> (\<forall> k. attained k \<longrightarrow> \<not> operates k)"
  using assms by auto

lemma immobility_at_both_extremes_of_a_hierarchy_does_not_measure_the_nobility_of_every_intermediate_operation:
  fixes earth middle god :: "'kind"
    and still :: "'kind \<Rightarrow> bool"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "rank earth < rank middle \<and> rank middle < rank god"
    "still earth \<and> \<not> still middle \<and> still god"
  shows "\<not> (\<forall> x y. still x \<longrightarrow> \<not> still y \<longrightarrow> rank y < rank x) \<and> \<not> (\<forall> x y. still x \<longrightarrow> \<not> still y \<longrightarrow> rank x < rank y)"
  using assms by (metis less_asym)

end
