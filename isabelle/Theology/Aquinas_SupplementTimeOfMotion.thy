theory Aquinas_SupplementTimeOfMotion
  imports Aquinas_SupplementMotionAndItsEnds Complex_Main
begin

lemma instantaneous_intention_transfers_to_arrival_only_with_exact_synchronization:
  fixes decision movementStart arrival :: "nat"
  assumes "decision = movementStart"
    "arrival = decision"
  shows "arrival = movementStart"
  using assms by auto

lemma a_resistance_law_with_only_a_medium_term_would_assign_zero_time_to_an_unresisting_medium:
  fixes resistance scale elapsed :: "nat"
  assumes "resistance = 0"
    "elapsed = scale * resistance"
  shows "elapsed = 0"
  using assms by simp

lemma a_zero_time_conclusion_from_unbounded_speed_requires_going_beyond_every_finite_bound:
  fixes speed :: "nat"
  shows "\<exists> bound. speed < bound"
  by (rule exI[of _ "Suc speed"]) simp

lemma equal_arrival_time_for_near_and_far_distances_conflicts_with_positive_additional_travel_time:
  fixes nearTime extra farTime :: "nat"
  assumes "farTime = nearTime + extra"
    "0 < extra"
  shows "nearTime \<noteq> farTime"
  using assms by arith

lemma abolition_of_celestial_time_would_exclude_duration_only_if_it_exhausted_all_temporal_order:
  fixes celestial succession movement :: "bool"
  assumes "\<not> celestial"
    "succession \<longrightarrow> celestial"
    "movement \<longrightarrow> succession"
  shows "\<not> movement"
  using assms by auto

lemma two_strictly_ordered_stages_of_a_traversal_cannot_be_measured_by_one_instant:
  fixes start middle finish :: "nat"
  assumes "start < middle \<and> middle < finish"
  shows "start \<noteq> finish"
  using three_operations_with_strictly_ordered_dates_occupy_more_than_one_instant[where gather=start and formation=middle and reunion=finish] assms by blast

lemma a_body_wholly_at_the_destination_cannot_still_have_a_part_at_a_different_origin:
  fixes leftPart :: "'kind"
    and origin destination :: "nat"
    and site :: "'kind \<Rightarrow> nat"
  assumes "origin \<noteq> destination"
    "site leftPart = origin"
  shows "\<not> (\<forall> k. site k = destination)"
  using assms by metis

lemma redirecting_attention_to_a_distant_place_can_leave_the_knower_at_one_unchanged_site:
  fixes before after :: "'kind"
    and subjectSite intendedSite :: "'kind \<Rightarrow> nat"
  assumes "subjectSite before = subjectSite after"
    "intendedSite before \<noteq> intendedSite after"
  shows "\<not> (\<forall> a b. subjectSite a = subjectSite b \<longrightarrow> intendedSite a = intendedSite b)"
  using assms by auto

lemma a_continuous_bodily_trajectory_reaches_each_strictly_intermediate_position_at_an_interior_time:
  fixes path :: "real \<Rightarrow> real"
    and start finish target :: "real"
  assumes "start \<le> finish"
    "continuous_on {start..finish} path"
    "path start < target \<and> target < path finish"
  shows "\<exists> t. start < t \<and> t < finish \<and> path t = target"
  proof -
    obtain t where bounds: "start \<le> t" "t \<le> finish" and atTarget: "path t = target" using IVT'[where a=start and b=finish and f=path and y=target] assms by fastforce
    have ne: "t \<noteq> start" "t \<noteq> finish" using assms(3) atTarget by auto
    have "start < t" "t < finish" using ne bounds by linarith+
    with atTarget show ?thesis by blast
  qed

lemma different_descriptions_of_a_single_instant_do_not_allow_two_distinct_sites_at_that_instant:
  fixes first last :: "'kind"
    and instant :: "'kind \<Rightarrow> nat"
    and position :: "nat \<Rightarrow> nat"
  assumes "instant first = instant last"
  shows "position (instant first) = position (instant last)"
  using assms by auto

lemma positive_journeys_shorter_than_any_assigned_perceptual_limit_can_still_have_different_durations:
  fixes threshold :: "real"
  assumes "0 < threshold"
  shows "\<exists> fast slow. 0 < fast \<and> fast < slow \<and> slow < threshold"
  proof -
    have "0 < threshold / 4 \<and> threshold / 4 < threshold / 2 \<and> threshold / 2 < threshold" using assms by linarith
    then show ?thesis by blast
  qed

lemma an_imperceptibly_short_delay_can_be_called_immediate_without_duration_equal_to_zero:
  fixes delay threshold :: "nat"
  assumes "0 < delay \<and> delay < threshold"
  shows "\<not> threshold \<le> delay \<and> delay \<noteq> 0"
  using the_pauline_image_of_an_eyeblink_is_compatible_with_an_interval_below_a_perceptual_threshold[where elapsed=delay and threshold=threshold] assms by auto

lemma a_will_directed_to_a_feasible_arrival_time_can_be_fulfilled_after_a_positive_journey:
  fixes departure duration appointed arrival :: "nat"
  assumes "0 < duration"
    "appointed = departure + duration"
    "arrival = appointed"
  shows "arrival = appointed \<and> departure < arrival"
  using assms by arith

lemma a_delay_distributed_over_the_motion_is_distinct_from_an_extra_segment_appended_after_it:
  fixes first second delay :: "nat"
  assumes "0 < delay"
  shows "first < first + delay \<and> (first + delay) + (second + delay) = (first + second) + (delay + delay)"
  using assms by arith

lemma removing_medium_resistance_can_remove_all_hindrance_in_one_case_and_leave_a_positive_floor_in_another:
  fixes mobile medium :: "nat"
  assumes "0 < mobile"
    "medium \<le> mobile"
  shows "max mobile medium = mobile \<and> 0 < max mobile 0 \<and> max (0::nat) 0 = 0"
  using assms by simp

lemma greater_motive_power_cannot_make_distinct_endpoint_positions_one_instant_for_a_single_valued_trajectory:
  fixes start finish :: "nat"
    and site :: "nat \<Rightarrow> nat"
  assumes "site start \<noteq> site finish"
  shows "start \<noteq> finish"
  using assms by auto

lemma two_subthreshold_travel_times_can_differ_by_a_positive_subthreshold_amount:
  fixes threshold :: "real"
  assumes "0 < threshold"
  shows "\<exists> fast slow. fast < slow \<and> slow < threshold \<and> 0 < slow - fast \<and> slow - fast < threshold"
  proof -
    obtain f s where h: "0 < f" "f < s" "s < threshold" using positive_journeys_shorter_than_any_assigned_perceptual_limit_can_still_have_different_durations[of threshold] assms by blast
    have "0 < s-f \<and> s-f < threshold" using h by linarith
    with h show ?thesis by blast
  qed

lemma a_stopped_celestial_clock_can_coexist_with_an_ordered_before_and_after_in_local_motion:
  fixes first last :: "nat"
    and celestialClock :: "nat \<Rightarrow> nat"
  assumes "first < last"
    "celestialClock first = celestialClock last"
  shows "(\<exists> a b. a < b \<and> celestialClock a = celestialClock b) \<and> first \<noteq> last"
  using assms by (metis less_irrefl)

end
