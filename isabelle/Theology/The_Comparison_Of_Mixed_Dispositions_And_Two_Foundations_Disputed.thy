theory The_Comparison_Of_Mixed_Dispositions_And_Two_Foundations_Disputed
  imports Hidden_Gifts_The_Measure_Of_Public_Conduct_And_The_Form_Of_Humility_Disputed
begin

lemma chrysostoms_comparison_of_the_pharisee_and_publican_changes_two_features_at_once: "(3 :: nat) > 4 - 2 \<and> \<not> (3 :: nat) > 4" by simp

lemma being_foundational_for_acquisition_is_distinct_from_being_highest_by_immediate_relation_to_the_last_end:
  fixes disposes reaches ranksFirst :: "'v \<Rightarrow> bool"
    and humility :: "'v"
  assumes "disposes humility"
    "\<not> reaches humility"
    "\<forall> v. ranksFirst v \<longrightarrow> reaches v"
  shows "\<exists> v. disposes v \<and> \<not> ranksFirst v"
  by (rule disposing_the_appetite_to_right_order_and_having_the_last_end_as_object_differ[where disposesToOrder=disposes and reachesLastEnd=reaches and ranksFirst=ranksFirst and humility=humility, OF assms])

lemma the_lukan_promise_of_exaltation_does_not_assign_humility_a_unique_reward_over_every_other_virtue:
  fixes promised :: "'v \<Rightarrow> 'r \<Rightarrow> bool"
    and humility other :: "'v"
    and spiritualGood :: "'r"
  assumes "promised humility spiritualGood"
    "promised other spiritualGood"
    "other \<noteq> humility"
  shows "promised humility spiritualGood \<and> \<not> (\<forall> v. promised v spiritualGood \<longrightarrow> v = humility)"
  using assms by blast

lemma a_remedy_christ_foregrounds_for_discipleship_need_not_be_highest_simply_by_virtue_of_its_teaching_role:
  fixes removesObstacle directlyUnites highest :: "'v \<Rightarrow> bool"
    and humility :: "'v"
  assumes "removesObstacle humility"
    "\<not> directlyUnites humility"
    "\<forall> v. highest v \<longrightarrow> directlyUnites v"
  shows "\<exists> v. removesObstacle v \<and> \<not> highest v"
  by (rule removing_an_obstacle_to_good_does_not_make_a_virtue_supreme_simply[where avertsHarm=removesObstacle and directlyUnitesToHighestGood=directlyUnites and highestSimply=highest and clemency=humility, OF assms])

lemma pauls_placement_of_charity_above_the_named_virtues_also_applies_to_the_humility_named_in_colossians_three:
  fixes named :: "'v \<Rightarrow> bool"
    and prior :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity humility :: "'v"
  assumes "named humility"
    "humility \<noteq> charity"
    "\<forall> v. named v \<longrightarrow> v \<noteq> charity \<longrightarrow> prior charity v"
  shows "prior charity humility"
  by (rule pauls_order_in_colossians_places_charity_above_the_mercy_he_has_already_named[where named=named and prior=prior and charity=charity and mercy=humility, OF assms])

lemma pride_changes_the_status_of_the_apparently_just_act_in_the_comparison_of_the_two_prayers:
  fixes appearsJust proud intactJustice :: "'a \<Rightarrow> bool"
    and pharisee :: "'a"
  assumes "appearsJust pharisee"
    "proud pharisee"
    "\<forall> a. intactJustice a \<longrightarrow> \<not> proud a"
  shows "\<exists> a. appearsJust a \<and> \<not> intactJustice a"
  using assms by blast

lemma the_foundations_of_humility_and_faith_correspond_to_obstacle_removal_and_a_direct_first_access:
  fixes removesObstacle presentsEnd preparatory intrinsic :: "'h \<Rightarrow> bool"
    and humility faith :: "'h"
  assumes "removesObstacle humility"
    "presentsEnd faith"
    "\<forall> h. removesObstacle h \<longrightarrow> preparatory h"
    "\<forall> h. presentsEnd h \<longrightarrow> intrinsic h"
  shows "preparatory humility \<and> intrinsic faith"
  by (rule removing_an_obstacle_and_giving_a_principle_are_distinct_kinds_of_priority[where removesObstacle=removesObstacle and presentsEnd=presentsEnd and preparatoryPriority=preparatory and intrinsicPriority=intrinsic and courage=humility and faith=faith, OF assms])

lemma a_correspondence_of_rewards_to_what_is_renounced_does_not_require_one_exclusive_ground_of_reward:
  fixes promise :: "'v \<Rightarrow> 'r \<Rightarrow> bool"
    and humility mourning :: "'v"
    and exaltation consolation :: "'r"
  assumes "promise humility exaltation"
    "promise mourning consolation"
    "humility \<noteq> mourning"
  shows "\<exists> v w r s. v \<noteq> w \<and> promise v r \<and> promise w s"
  using assms by blast

lemma removing_the_search_for_earthly_status_can_prepare_access_without_itself_being_the_immediate_union_sought:
  fixes prepares directlyReaches greatest :: "'v \<Rightarrow> bool"
    and humility :: "'v"
  assumes "prepares humility"
    "\<not> directlyReaches humility"
    "\<forall> v. greatest v \<longrightarrow> directlyReaches v"
  shows "\<exists> v. prepares v \<and> \<not> greatest v"
  by (rule disposing_the_appetite_to_right_order_and_having_the_last_end_as_object_differ[where disposesToOrder=prepares and reachesLastEnd=directlyReaches and ranksFirst=greatest and humility=humility, OF assms])

end
