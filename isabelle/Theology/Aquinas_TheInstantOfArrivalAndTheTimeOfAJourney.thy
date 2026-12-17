theory Aquinas_TheInstantOfArrivalAndTheTimeOfAJourney
  imports Aquinas_AContinuousPassageAndAChangeBetweenEndpoints
begin

lemma a_positive_transit_time_is_comparable_to_another_positive_time_even_when_the_motion_is_very_fast:
  fixes bodyTime spiritTime :: "real"
  assumes "0 < bodyTime"
    "\<not> (\<exists> ratio::real. 0 < ratio \<and> spiritTime = ratio * bodyTime)"
  shows "\<not> 0 < spiritTime"
  proof
  assume pos: "0 < spiritTime"
  have r: "0 < spiritTime / bodyTime" using assms pos by simp
  have eq: "spiritTime = (spiritTime / bodyTime) * bodyTime" using assms by simp
  show False using assms r eq by blast
qed

lemma instantaneity_in_the_historical_example_of_illumination_transfers_only_if_greater_simplicity_preserves_the_time_class:
  fixes light journey :: "'kind"
    and simpler :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and instantaneous :: "'kind \<Rightarrow> bool"
  assumes "instantaneous light"
    "simpler journey light"
    "\<forall> x y. simpler x y \<longrightarrow> instantaneous y \<longrightarrow> instantaneous x"
  shows "instantaneous light \<and> instantaneous journey"
  using assms by blast

lemma if_every_earlier_stage_is_either_wholly_at_origin_or_divides_the_agent_the_objection_leaves_only_rest_before_arrival:
  fixes finish :: "'kind"
    and prior origin splitField divided :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. prior t \<longrightarrow> origin t \<or> splitField t"
    "\<forall> t. splitField t \<longrightarrow> divided t"
    "\<forall> t. \<not> divided t"
    "\<not> origin finish"
  shows "(\<forall> t. prior t \<longrightarrow> origin t) \<and> \<not> prior finish"
  using assms by blast

lemma time_as_the_number_of_before_and_after_applies_to_an_ordered_change_of_place:
  fixes first last :: "nat"
    and counted :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "first < last"
    "\<forall> u v. u < v \<longrightarrow> counted u v"
  shows "counted first last \<and> first \<noteq> last"
  using assms by auto

lemma a_predicate_may_hold_before_every_instant_below_a_boundary_without_having_a_last_prior_instant:
  fixes boundary :: "real"
    and oldState newState :: "real \<Rightarrow> bool"
  assumes "\<forall> t. t < boundary \<longrightarrow> oldState t"
    "newState boundary \<and> \<not> oldState boundary"
  shows "(\<forall> t. t < boundary \<longrightarrow> (\<exists> s. t < s \<and> s < boundary \<and> oldState s)) \<and> (newState boundary \<and> \<not> oldState boundary)"
  proof -
  have d: "\<forall>t<boundary. \<exists>s. t < s \<and> s < boundary \<and> oldState s" using assms dense by blast
  then show ?thesis using assms by blast
qed

lemma remaining_at_the_origin_on_an_interval_including_its_last_instant_contradicts_arrival_elsewhere_at_that_instant:
  fixes finish :: "'person"
    and origin goal :: "'kind"
    and inRest :: "'person \<Rightarrow> bool"
    and position :: "'person \<Rightarrow> 'kind"
  assumes "origin \<noteq> goal"
    "position finish = goal"
    "\<forall> t. inRest t \<longrightarrow> position t = origin"
  shows "\<not> inRest finish \<and> \<not> (\<forall> t. inRest t)"
  using assms by metis

lemma the_last_presence_at_an_origin_and_the_first_presence_at_a_distinct_goal_must_have_distinct_dates:
  fixes origin goal :: "'kind"
    and departure arrival :: "'person"
    and site :: "'person \<Rightarrow> 'kind"
  assumes "site departure = origin"
    "site arrival = goal"
    "origin \<noteq> goal"
  shows "departure \<noteq> arrival \<and> \<not> (\<exists> t. t = departure \<and> t = arrival)"
  using two_diverse_places_require_distinct_instants[where old=origin and new=goal and last=departure and first=arrival and position=site] assms by blast

lemma a_successive_local_clock_can_register_two_stages_even_if_the_heavenly_clock_has_the_same_reading_at_both:
  fixes first last :: "nat"
    and celestial localClock :: "nat \<Rightarrow> nat"
  assumes "first < last"
    "celestial first = celestial last"
    "localClock first \<noteq> localClock last"
  shows "((\<exists> u v. u < v \<and> celestial u = celestial v) \<and> first \<noteq> last) \<and> \<not> (\<forall> u v. celestial u = celestial v \<longrightarrow> localClock u = localClock v)"
  using a_stopped_celestial_clock_can_coexist_with_an_ordered_before_and_after_in_local_motion[where first=first and last=last and celestialClock=celestial] assms by blast

lemma a_discrete_successor_order_cannot_preserve_and_reflect_all_the_intermediate_stages_of_a_dense_interval:
  fixes n :: "nat"
    and start finish :: "real"
    and stageFor :: "real \<Rightarrow> nat"
  assumes "start < finish"
  shows "\<not> (\<forall> t. start < t \<longrightarrow> t < finish \<longrightarrow> n < stageFor t \<and> stageFor t < n + 1)"
  proof
  assume h: "\<forall>t. start < t \<longrightarrow> t < finish \<longrightarrow> n < stageFor t \<and> stageFor t < n + 1"
  obtain t where t: "start < t" "t < finish" using dense assms by blast
  obtain left: "n < stageFor t" and right: "stageFor t < n+1" using h t by blast
  from left right show False by presburger
qed

lemma two_feasible_journeys_of_one_power_can_have_different_durations_when_the_will_determines_their_pace:
  fixes quick slow :: "nat"
    and feasible chosenFirst chosenSecond :: "nat \<Rightarrow> bool"
  assumes "feasible quick \<and> feasible slow"
    "0 < quick \<and> quick < slow"
    "chosenFirst quick \<and> chosenSecond slow"
  shows "((feasible quick \<and> chosenFirst quick) \<and> (feasible slow \<and> chosenSecond slow)) \<and> \<not> (\<forall> u v. feasible u \<longrightarrow> feasible v \<longrightarrow> u = v)"
  using assms by (metis less_irrefl)

lemma illumination_as_a_terminal_alteration_and_local_motion_in_its_own_right_have_different_temporal_roles:
  fixes light journey :: "'kind"
    and terminal localMove instantExample :: "'kind \<Rightarrow> bool"
  assumes "terminal light \<and> instantExample light"
    "localMove journey \<and> \<not> terminal journey"
    "\<forall> x. instantExample x \<longrightarrow> terminal x"
  shows "(light \<noteq> journey \<and> localMove journey) \<and> \<not> instantExample journey"
  using assms by metis

lemma successive_discrete_dates_have_no_intermediate_date_while_a_continuous_change_still_crosses_its_middle:
  fixes n :: "nat"
    and path :: "real \<Rightarrow> real"
    and start finish target :: "real"
  assumes "start \<le> finish"
    "continuous_on {start..finish} path"
    "path start < target \<and> target < path finish"
  shows "\<not> (\<exists> k::nat. n < k \<and> k < n + 1) \<and> (\<exists> t. start < t \<and> t < finish \<and> path t = target)"
  proof -
  have no: "\<not> (\<exists>k::nat. n < k \<and> k < n+1)" by presburger
  with a_continuous_bodily_trajectory_reaches_each_strictly_intermediate_position_at_an_interior_time[where path=path and start=start and finish=finish and target=target] assms show ?thesis by blast
qed

end
