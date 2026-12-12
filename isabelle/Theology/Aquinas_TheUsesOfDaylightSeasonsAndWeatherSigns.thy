theory Aquinas_TheUsesOfDaylightSeasonsAndWeatherSigns
  imports Aquinas_TheDaysOfAdorningAndTheDelayedNamingOfTheLuminaries
begin

lemma the_prohibition_of_fearing_omens_reaches_every_celestial_sign_only_if_every_sign_calls_for_that_fear:
  fixes sign :: "'kind"
    and madeAsSign requiresFear :: "'kind \<Rightarrow> bool"
  assumes "\<not> requiresFear sign"
    "\<forall> s. madeAsSign s \<longrightarrow> requiresFear s"
  shows "\<not> madeAsSign sign \<and> (madeAsSign sign \<longrightarrow> \<not> (\<forall> s. madeAsSign s \<longrightarrow> requiresFear s))"
  using assms by blast

lemma a_causal_luminary_is_excluded_from_the_class_of_signs_only_by_a_disjointness_premise:
  fixes luminary change :: "'kind"
    and causes signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "causes luminary change"
    "\<forall> x y. causes x y \<longrightarrow> \<not> signifies x y"
  shows "\<not> signifies luminary change \<and> (signifies luminary change \<longrightarrow> \<not> (\<forall> x y. causes x y \<longrightarrow> \<not> signifies x y))"
  using assms by blast

lemma the_day_one_distinction_rules_out_a_later_star_as_the_original_marker_of_that_very_distinction:
  fixes light sun :: "'kind"
    and formed :: "'kind \<Rightarrow> nat"
    and solarMark dayDistinguished :: "nat \<Rightarrow> bool"
  assumes "formed light < formed sun"
    "\<forall> t. solarMark t \<longrightarrow> formed sun \<le> t"
    "dayDistinguished (formed light)"
  shows "(light \<noteq> sun \<and> \<not> solarMark (formed light)) \<and> \<not> (\<forall> t. dayDistinguished t \<longrightarrow> solarMark t)"
  proof -
  note h = stellar_signs_dating_from_the_fourth_day_cannot_mark_the_earlier_first_light[where light=light and sun=sun and formed=formed and sunMark=solarMark, OF assms(1,2)]
  show ?thesis using h assms(3) by blast
qed

lemma taking_the_earth_as_the_complete_end_of_a_more_noble_luminary_conflicts_with_the_objectors_order_of_ends:
  fixes earth light :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and completeEnd :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "rank earth < rank light"
    "\<forall> x y. completeEnd x y \<longrightarrow> rank x \<le> rank y"
  shows "\<not> completeEnd light earth \<and> earth \<noteq> light"
  using assms by (metis leD less_irrefl)

lemma the_first_lunar_phase_is_a_counterexample_to_governing_the_entire_night_at_every_phase:
  fixes first :: "'kind"
    and entireNight :: "'kind \<Rightarrow> bool"
    and office :: "bool"
  assumes "\<not> entireNight first"
    "office \<longrightarrow> (\<forall> p. entireNight p)"
  shows "\<not> office \<and> \<not> (\<forall> p. entireNight p)"
  using assms by blast

lemma the_text_assigns_the_lights_both_to_illumination_and_to_marking_times:
  fixes light :: "'kind"
    and illumines marksTimes :: "'kind \<Rightarrow> bool"
  assumes "illumines light \<and> marksTimes light"
  shows "(\<exists> x. illumines x \<and> marksTimes x) \<and> \<not> (\<forall> x. illumines x \<longrightarrow> \<not> marksTimes x)"
  using assms by blast

lemma moses_can_select_human_service_from_the_ends_of_a_created_light_without_exhausting_its_ends:
  fixes service glory :: "'kind"
    and endOfLight namedHere :: "'kind \<Rightarrow> bool"
  assumes "namedHere service \<and> endOfLight service"
    "endOfLight glory \<and> \<not> namedHere glory"
  shows "(service \<noteq> glory \<and> endOfLight glory) \<and> \<not> (\<forall> x. endOfLight x \<longrightarrow> namedHere x)"
  using assms by blast

lemma a_weather_sign_can_guide_the_timing_of_a_work_without_performing_the_work_for_the_person:
  fixes light :: "'person"
    and weather work :: "'kind"
    and marks :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and guides :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and serves performs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "marks light weather"
    "guides weather work"
    "\<forall> x s w. marks x s \<longrightarrow> guides s w \<longrightarrow> serves x w"
    "\<not> performs light work"
  shows "(serves light work \<and> \<not> performs light work) \<and> \<not> (\<forall> x w. serves x w \<longrightarrow> performs x w)"
  proof -
  note h = lights_signify_seasons_and_serve_human_action[where light=light and season=weather and work=work and marks=marks and guides=guides and serves=serves, OF assms(1,2,3)]
  show ?thesis using h assms(4) by blast
qed

lemma two_choices_under_the_same_celestial_configuration_preclude_a_forecast_of_every_free_choice_from_configuration_alone:
  fixes act refrain :: "'kind"
    and configuration :: "'kind \<Rightarrow> 'person"
    and chosen :: "'kind \<Rightarrow> bool"
  assumes "configuration act = configuration refrain"
    "chosen act \<and> \<not> chosen refrain"
  shows "\<not> (\<exists>forecast. \<forall> s. chosen s \<longleftrightarrow> forecast (configuration s))"
  using assms by metis

lemma an_observable_cause_can_supply_evidence_for_its_unobserved_effect:
  fixes light change :: "'kind"
    and observed :: "'kind \<Rightarrow> bool"
    and causes entails signOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "observed light"
    "causes light change"
    "\<forall> x y. causes x y \<longrightarrow> entails x y"
    "\<forall> x y. observed x \<longrightarrow> entails x y \<longrightarrow> signOf x y"
  shows "(causes light change \<and> signOf light change) \<and> \<not> (\<forall> x y. causes x y \<longrightarrow> \<not> signOf x y)"
  using assms by blast

lemma a_common_day_and_night_cycle_can_precede_the_particular_differences_between_hotter_and_colder_days:
  fixes earlier later :: "'kind"
    and common special :: "'kind \<Rightarrow> bool"
  assumes "common earlier \<and> \<not> special earlier"
    "common later \<and> special later"
  shows "(earlier \<noteq> later \<and> common earlier \<and> special later) \<and> \<not> (\<forall> t. common t \<longrightarrow> special t)"
  using assms by blast

lemma a_more_noble_part_can_serve_a_lesser_part_when_the_integrity_of_the_whole_is_the_end:
  fixes earth light person whole :: "nat"
    and supportsLesser :: "bool"
  assumes "earth < light \<and> light < person"
    "light < whole"
    "supportsLesser"
  shows "(earth < person \<and> earth < whole \<and> supportsLesser) \<and> \<not> (supportsLesser \<longrightarrow> light \<le> earth)"
  using assms by arith

lemma the_office_of_governing_the_night_may_be_exercised_at_full_moon_although_it_is_not_exercised_through_every_night:
  fixes full crescent :: "'kind"
    and nightRule :: "'kind \<Rightarrow> bool"
  assumes "nightRule full \<and> \<not> nightRule crescent"
  shows "(\<exists> p. nightRule p) \<and> (\<not> (\<forall> p. nightRule p) \<and> full \<noteq> crescent)"
  using assms by blast

lemma an_incomplete_illumination_visible_from_earth_does_not_require_an_incomplete_lunar_substance:
  fixes young full :: "'kind"
    and visible integrity :: "'kind \<Rightarrow> nat"
  assumes "visible young < visible full"
    "integrity young = integrity full"
  shows "(young \<noteq> full \<and> integrity young = integrity full) \<and> \<not> (\<forall> x y. visible x < visible y \<longrightarrow> integrity x < integrity y)"
  using assms by (metis less_irrefl)

end
