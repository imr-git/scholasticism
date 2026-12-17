theory Aquinas_AContinuousPassageAndAChangeBetweenEndpoints
  imports Aquinas_TheMovingBodyAndTheSuccessiveApplicationOfPower Aquinas_SupplementTimeOfMotion
begin

lemma a_finite_list_of_contacts_cannot_include_every_point_strictly_inside_a_nonempty_real_interval:
  fixes start finish :: "real"
    and contacts :: "real set"
  assumes "start < finish" "finite contacts"
  shows "\<exists> x. start < x \<and> x < finish \<and> x \<notin> contacts"
  proof -
  have many: "infinite {start<..<finish}" using assms by simp
  then have "\<not> {start<..<finish} \<subseteq> contacts" using finite_subset assms by blast
  then show ?thesis by auto
qed

lemma thinking_of_gaul_and_then_syria_without_italy_supplies_a_sequence_of_objects_which_need_not_be_a_journey_of_the_thinker:
  fixes gaul italy syria :: "'kind"
    and thought :: "bool \<Rightarrow> 'kind"
  assumes "thought False = gaul"
    "thought True = syria"
    "italy \<noteq> gaul \<and> italy \<noteq> syria"
  shows "(\<exists> t. thought t = gaul) \<and> (\<exists> t. thought t = syria) \<and> \<not> (\<exists> t. thought t = italy)"
  using a_discontinuous_change_can_omit_an_intermediate_place[where start=gaul and middle=italy and finish=syria and atStep=thought] assms by blast

lemma the_argument_from_completed_change_to_an_intermediate_location_needs_an_earlier_phase_at_neither_endpoint:
  fixes finish :: "'person"
    and origin goal :: "'kind"
    and position :: "'person \<Rightarrow> 'kind"
    and before :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and intermediate :: "'kind \<Rightarrow> bool"
  assumes "\<exists> t. before t finish \<and> position t \<noteq> origin \<and> position t \<noteq> goal"
    "\<forall> p. p \<noteq> origin \<longrightarrow> p \<noteq> goal \<longrightarrow> intermediate p"
  shows "\<exists> t. before t finish \<and> intermediate (position t)"
  using assms by blast

lemma a_continuous_path_across_two_prescribed_interior_positions_hits_the_lower_one_before_a_visit_to_the_higher_one:
  fixes path :: "real \<Rightarrow> real"
    and start finish lower higher :: "real"
  assumes "start \<le> finish"
    "continuous_on {start..finish} path"
    "path start < lower \<and> lower < higher \<and> higher < path finish"
  shows "\<exists> u v. start < u \<and> u < v \<and> v < finish \<and> path u = lower \<and> path v = higher"
  proof -
  obtain v where v: "start < v" "v < finish" "path v = higher" using a_continuous_bodily_trajectory_reaches_each_strictly_intermediate_position_at_an_interior_time[where path=path and start=start and finish=finish and target=higher] assms by (metis order_less_trans)
  have segment: "continuous_on {start..v} path" using assms(2) v(2) by (intro continuous_on_subset[of "{start..finish}" _ "{start..v}"]; auto)
  obtain u where "start < u" "u < v" "path u = lower" using a_continuous_bodily_trajectory_reaches_each_strictly_intermediate_position_at_an_interior_time[where path=path and start=start and finish=v and target=lower] assms v segment by auto
  with v show ?thesis by blast
qed

lemma between_two_translations_of_a_body_one_palm_long_there_is_another_whose_two_ends_lie_strictly_between_the_corresponding_ends:
  fixes a b :: "real"
  assumes "0 \<le> a \<and> a < b \<and> b \<le> 1"
  shows "\<exists> c::real. a < c \<and> c < b \<and> a + 1 < c + 1 \<and> c + 1 < b + 1 \<and> 0 < c \<and> c < 1"
  proof -
  obtain c::real where c: "a < c" "c < b" using assms dense by blast
  have "a + 1 < c + 1" "c + 1 < b + 1" "0 < c" "c < 1" using c assms by auto
  with c show ?thesis by blast
qed

lemma a_continuous_return_to_the_initial_position_need_not_be_rest_throughout_the_intervening_time:
  shows "\<exists> f::real \<Rightarrow> real. continuous_on UNIV f \<and> f 0 = f 2 \<and> f 1 \<noteq> f 0"
  proof -
  have c: "continuous_on UNIV (\<lambda>t::real. t * (2-t))" by (intro continuous_intros)
  show ?thesis using c by (intro exI[of _ "\<lambda>t::real. t * (2-t)"]; simp)
qed

lemma a_two_stage_change_can_reach_its_destination_without_visiting_the_numerical_midpoint:
  shows "\<exists> f::bool \<Rightarrow> nat. f False = 0 \<and> f True = 2 \<and> \<not> (\<exists> t. f t = 1)"
  by (rule exI[of _ "\<lambda>t::bool. if t then (2::nat) else 0"]; auto)

lemma the_size_of_the_field_of_a_dimensionless_agent_can_be_positive_and_need_not_equal_the_size_of_the_agent:
  fixes rangeLength agentMeasure :: "nat"
  assumes "0 < rangeLength"
    "agentMeasure = 0"
  shows "rangeLength \<noteq> agentMeasure \<and> \<not> rangeLength = 0"
  using assms by auto

lemma the_persistence_of_the_thinkers_location_distinguishes_the_change_of_intentional_object_from_local_motion:
  fixes early late :: "'kind"
    and subjectSite thoughtOf :: "'kind \<Rightarrow> nat"
  assumes "subjectSite early = subjectSite late"
    "thoughtOf early \<noteq> thoughtOf late"
  shows "(subjectSite early = subjectSite late \<and> thoughtOf early \<noteq> thoughtOf late) \<and> \<not> (\<forall> t u. subjectSite t = subjectSite u \<longrightarrow> thoughtOf t = thoughtOf u)"
  using redirecting_attention_to_a_distant_place_can_leave_the_knower_at_one_unchanged_site[where before=early and after=late and subjectSite=subjectSite and intendedSite=thoughtOf] assms by blast

lemma the_arrival_is_a_boundary_for_the_continuous_passage_and_a_member_of_the_sequence_for_the_discrete_passage:
  fixes n :: "nat"
  shows "n < n + 1 \<and> \<not> (\<exists> k::nat. n < k \<and> k < n + 1)"
  by presburger

end
