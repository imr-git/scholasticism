theory Aquinas_TimeAtTheBeginningAndTheMeasuresOfChange
  imports Aquinas_TheEmpyreanArgumentsFromGenesisAndTheOrderOfGlory
begin

lemma describing_two_creatures_as_without_times_excludes_their_beginning_with_time_only_if_the_description_has_that_temporal_force:
  fixes angel matter firstTime :: "'kind"
    and withoutTimes :: "'kind \<Rightarrow> bool"
    and starts :: "'kind \<Rightarrow> nat"
  assumes "withoutTimes angel \<and> withoutTimes matter"
    "\<forall> x. withoutTimes x \<longrightarrow> starts x \<noteq> starts firstTime"
  shows "starts matter \<noteq> starts firstTime \<and> starts angel \<noteq> starts firstTime"
  using assms by blast

lemma a_stage_without_day_or_night_excludes_time_only_if_the_named_divisions_are_already_necessary_for_every_temporal_stage:
  fixes first :: "'kind"
    and temporal day night :: "'kind \<Rightarrow> bool"
  assumes "\<not> day first \<and> \<not> night first"
    "\<forall> s. temporal s \<longrightarrow> day s \<or> night s"
  shows "\<not> temporal first"
  using assms by blast

lemma identifying_temporal_measure_with_the_motion_of_the_second_day_firmament_would_exclude_time_before_that_motion:
  fixes first second :: "'kind"
    and date :: "'kind \<Rightarrow> nat"
    and temporal :: "'kind \<Rightarrow> bool"
  assumes "date first < date second"
    "\<forall> s. temporal s \<longrightarrow> date second \<le> date s"
  shows "\<not> temporal first"
  using assms by (meson not_le)

lemma priority_of_motion_to_time_gives_motion_a_place_on_the_list_of_first_things_only_if_the_list_is_closed_under_that_priority:
  fixes motion time :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and listed :: "'kind \<Rightarrow> bool"
  assumes "prior motion time"
    "listed time"
    "\<forall> x y. prior x y \<longrightarrow> listed y \<longrightarrow> listed x"
  shows "listed motion \<and> (\<not> listed motion \<longrightarrow> \<not> (\<forall> x y. prior x y \<longrightarrow> listed y \<longrightarrow> listed x))"
  using assms by blast

lemma the_extrinsic_character_of_both_measures_implies_a_separate_listing_for_place_only_if_that_character_settles_membership:
  fixes time place :: "'kind"
    and exterior listed :: "'kind \<Rightarrow> bool"
  assumes "exterior time \<and> exterior place"
    "listed time"
    "\<forall> x y. exterior x \<longrightarrow> exterior y \<longrightarrow> listed x \<longrightarrow> listed y"
  shows "listed place"
  using assms by blast

lemma the_temporal_reading_of_the_beginning_locates_both_orders_at_one_origin_without_identifying_augustines_three_interpretations:
  fixes angel body timeReading priorityReading wordReading :: "'kind"
    and proposed followed :: "'kind \<Rightarrow> bool"
    and begins :: "'kind \<Rightarrow> nat"
    and firstTime :: "nat"
  assumes "proposed priorityReading \<and> proposed wordReading"
    "followed timeReading"
    "followed timeReading \<longrightarrow> begins angel = firstTime \<and> begins body = firstTime"
    "timeReading \<noteq> priorityReading \<and> timeReading \<noteq> wordReading"
  shows "(begins angel = begins body \<and> begins angel = firstTime) \<and> (proposed priorityReading \<and> proposed wordReading) \<and> timeReading \<noteq> priorityReading \<and> timeReading \<noteq> wordReading"
  using assms by metis

lemma the_interval_before_the_later_formation_requires_some_temporal_measure_on_the_reading_that_admits_an_earlier_stage:
  fixes stage :: "'kind"
    and early duration measurable firmamentClock :: "'kind \<Rightarrow> bool"
  assumes "early stage"
    "\<forall> s. early s \<longrightarrow> duration s"
    "\<forall> s. duration s \<longrightarrow> measurable s"
    "\<not> firmamentClock stage"
  shows "(measurable stage \<and> \<not> firmamentClock stage) \<and> \<not> (\<forall> s. measurable s \<longrightarrow> firmamentClock s)"
  proof -
  have h: "measurable stage" using temporal_priority_requires_a_measure_of_duration[where earlyFormation=early and durationBefore=duration and measurable=measurable, OF assms(2,3)] assms(1) by blast
  show ?thesis using h assms(4) by blast
qed

lemma priority_in_origin_allows_two_first_principles_to_precede_their_formation_and_time_without_an_earlier_duration:
  fixes angel matter formation time :: "'kind"
    and naturalPriority :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and begins :: "'kind \<Rightarrow> nat"
  assumes "naturalPriority angel time \<and> naturalPriority matter formation"
    "begins angel = begins time \<and> begins matter = begins formation"
  shows "(naturalPriority angel time \<and> \<not> (begins angel < begins time)) \<and> (naturalPriority matter formation \<and> \<not> (begins matter < begins formation))"
  using assms by auto

lemma what_is_prior_to_the_measure_of_its_own_change_in_origin_need_not_exist_for_a_time_before_that_measure:
  fixes subject change :: "'kind"
    and presupposes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and begins :: "'kind \<Rightarrow> nat"
  assumes "presupposes change subject"
    "begins subject = begins change"
  shows "presupposes change subject \<and> \<not> (begins subject < begins change) \<and> \<not> (\<forall> x y. presupposes y x \<longrightarrow> begins x < begins y)"
  using assms by (metis less_irrefl)

lemma elapsed_time_can_precede_its_later_day_and_night_divisions_as_the_earliest_days_precede_their_stellar_markers:
  fixes first later :: "'kind"
    and elapsed dayOrNight :: "'kind \<Rightarrow> bool"
  assumes "elapsed first"
    "\<not> dayOrNight first"
    "elapsed later \<and> dayOrNight later"
  shows "\<not> (\<forall> t. elapsed t \<longrightarrow> dayOrNight t) \<and> (elapsed later \<and> dayOrNight later) \<and> first \<noteq> later"
  proof -
  note h = the_first_days_precede_their_stellar_markers[where firstDay=first and elapsed=elapsed and markedByLuminaries=dayOrNight, OF assms(1,2)]
  show ?thesis using h assms(2,3) by blast
qed

lemma a_succession_of_angelic_acts_can_supply_the_first_before_and_after_even_if_the_firmament_does_not_yet_move:
  fixes thought desire firstSphere :: "'kind"
    and instant :: "'kind \<Rightarrow> nat"
    and belongsToSphere :: "'kind \<Rightarrow> bool"
  assumes "instant thought < instant desire"
    "instant desire < instant firstSphere"
    "\<forall> x. belongsToSphere x \<longrightarrow> instant firstSphere \<le> instant x"
  shows "(instant thought < instant firstSphere \<and> \<not> belongsToSphere thought) \<and> (\<exists> a b. instant a < instant b \<and> \<not> belongsToSphere a \<and> \<not> belongsToSphere b)"
  proof -
  have t: "instant thought < instant firstSphere" using assms(1,2) by linarith
  have n: "\<not> belongsToSphere thought" using t assms(3)[rule_format, of thought] by linarith
  have d: "\<not> belongsToSphere desire" using assms(2) assms(3)[rule_format, of desire] by linarith
  show ?thesis using t n d assms(1) by blast
qed

lemma a_common_measure_applies_to_more_than_the_motion_belonging_to_one_moving_subject:
  fixes first second :: "'kind"
    and timed byThisMotion :: "'kind \<Rightarrow> bool"
  assumes "byThisMotion first \<and> timed first"
    "timed second \<and> \<not> byThisMotion second"
  shows "(timed first \<and> timed second) \<and> first \<noteq> second \<and> \<not> (\<forall> x. timed x \<longrightarrow> byThisMotion x)"
  using assms by blast

lemma a_simultaneously_given_container_and_a_duration_actual_only_at_each_present_have_different_modes_of_concreation:
  fixes first later :: "nat"
    and here there :: "'kind"
    and holdsPlace :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
    and actualMoment :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "first < later"
    "holdsPlace here first \<and> holdsPlace there first"
    "\<forall> i t. actualMoment i t \<longleftrightarrow> i = t"
  shows "(holdsPlace here first \<and> holdsPlace there first) \<and> actualMoment first first \<and> \<not> actualMoment later first \<and> \<not> (\<forall> i. actualMoment i first)"
  using assms by (metis less_irrefl)

end
