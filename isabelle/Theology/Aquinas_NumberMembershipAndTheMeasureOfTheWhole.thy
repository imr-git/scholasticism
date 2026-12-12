theory Aquinas_NumberMembershipAndTheMeasureOfTheWhole
  imports Aquinas_TheCrownAndTheCertaintyOfTheEnd
begin

lemma adding_a_positive_number_to_the_same_population_increases_its_count:
  fixes oldCount added newCount :: "nat"
  assumes "0 < added"
    "newCount = oldCount + added"
  shows "oldCount < newCount \<and> oldCount \<noteq> newCount"
  using assms by presburger

lemma the_inference_from_no_assignable_reason_to_no_fixed_count_requires_assignability_to_the_inquirer:
  fixes count :: "nat"
    and fixed hasReason canAssign :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. fixed n \<longrightarrow> hasReason n"
    "\<forall> n. hasReason n \<longrightarrow> canAssign n"
    "\<not> canAssign count"
  shows "\<not> fixed count"
  using assms by auto

lemma a_fixed_count_cannot_entail_a_majority_of_the_saved_if_the_contrary_inequality_is_granted:
  fixes saved lost :: "nat"
    and fixed :: "bool"
  assumes "fixed \<longrightarrow> lost < saved"
    "saved < lost"
  shows "\<not> fixed"
  using assms by auto

lemma a_count_neither_augmentable_nor_diminishable_has_one_value_across_the_compared_states:
  fixes measure :: "'kind \<Rightarrow> nat"
    and fixedCount :: "nat"
  assumes "\<forall> s. \<not> fixedCount < measure s"
    "\<forall> s. \<not> measure s < fixedCount"
  shows "\<forall> s. measure s = fixedCount"
  proof
  fix s
  show "measure s = fixedCount" using assms(1)[rule_format,of s] assms(2)[rule_format,of s] by presburger
qed

lemma personal_determination_fixes_the_count_although_a_cutoff_on_count_does_not_determine_each_person:
  fixes elected included :: "'kind \<Rightarrow> bool"
    and count :: "('kind \<Rightarrow> bool) \<Rightarrow> nat"
    and person :: "'kind"
  assumes "\<forall> x. elected x \<longrightarrow> included x"
    "\<forall> x. included x \<longrightarrow> elected x"
    "elected person"
  shows "count elected = count included \<and> included person"
  using fixed_persons_determine_the_count[where elect=elected and included=included and number=count, OF assms(1,2)] assms(1,3) by blast

lemma two_singleton_selections_can_have_identical_counts_and_different_members:
  fixes first second :: "'kind"
    and count :: "('kind \<Rightarrow> bool) \<Rightarrow> nat"
  assumes "first \<noteq> second"
    "\<forall> x. count (%y. y = x) = 1"
  shows "count (%y. y = first) = count (%y. y = second) \<and> \<not> ((%y. y = first) = (%y. y = second))"
  proof -
  have eq: "count (%y. y = first) = count (%y. y = second)" using assms(2)[rule_format,of first] assms(2)[rule_format,of second] by simp
  have d: "(%y. y = first) \<noteq> (%y. y = second)" using assms(1) by (metis fun_cong)
  show ?thesis using eq d by blast
qed

lemma a_room_dimension_can_be_selected_principally_when_different_counts_of_stones_meet_the_same_dimension:
  fixes pairs :: "nat"
  assumes "0 < pairs"
  shows "pairs + pairs = 2 * pairs \<and> pairs \<noteq> 2 * pairs"
  using assms by presburger

lemma the_three_proposed_angelic_computations_need_not_give_the_same_number:
  fixes fallen faithful created :: "nat"
  assumes "0 < fallen"
    "created = fallen + faithful"
  shows "fallen < fallen + created \<and> faithful < fallen + created"
  using assms by presburger

lemma increase_among_the_presently_just_does_not_increase_the_same_number_of_the_finally_elect:
  fixes currentEarly currentLate finalEarly finalLate :: "nat"
  assumes "currentEarly < currentLate"
    "finalEarly = finalLate"
  shows "\<not> (currentEarly = finalEarly \<and> currentLate = finalLate)"
  using assms by presburger

lemma a_determinate_whole_and_its_other_parts_can_single_out_one_number_for_the_remaining_part:
  fixes total remainder a b :: "nat"
  assumes "a + remainder = total"
    "b + remainder = total"
  shows "a = b"
  using assms by presburger

lemma majority_in_daily_competence_is_compatible_with_a_minority_in_a_higher_attainment:
  fixes total practical deep :: "nat"
  assumes "total = 10"
    "practical = 8"
    "deep = 2"
  shows "total - practical < practical \<and> deep < total - deep \<and> practical \<noteq> deep"
  using assms by presburger

end
