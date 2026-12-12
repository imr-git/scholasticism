theory Moral_Old_Precepts
  imports Moral_Old_Law
begin

lemma many_prescriptions_can_be_unified_by_one_end:
  fixes goalOf :: "'p \<Rightarrow> 'g"
    and first second :: "'p"
  assumes "first \<noteq> second"
    "goalOf first = goalOf second"
  shows "\<not> (\<forall> x y. goalOf x = goalOf y \<longrightarrow> x = y)"
  using assms by blast

lemma friendship_with_a_good_god_requires_moral_direction:
  fixes friendship likeness virtuous :: "'p \<Rightarrow> bool"
    and a :: "'p"
  assumes "friendship a"
    "\<forall> x. friendship x \<longrightarrow> likeness x"
    "\<forall> x. likeness x \<longrightarrow> virtuous x"
  shows "virtuous a"
  using assms by blast

lemma ceremonial_precept_determines_worship:
  fixes specifiesWorship outwardObservance ceremonial :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "specifiesWorship p"
    "\<forall> x. specifiesWorship x \<longrightarrow> outwardObservance x"
    "\<forall> x. specifiesWorship x \<longrightarrow> outwardObservance x \<longrightarrow> ceremonial x"
  shows "ceremonial p"
  using assms by blast

lemma the_three_kinds_of_precept_follow_the_form_of_direction:
  fixes naturalRule worshipDetermination justiceDetermination moral ceremonial judicial :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "naturalRule p \<or> worshipDetermination p \<or> justiceDetermination p"
    "\<forall> x. naturalRule x \<longrightarrow> moral x"
    "\<forall> x. worshipDetermination x \<longrightarrow> ceremonial x"
    "\<forall> x. justiceDetermination x \<longrightarrow> judicial x"
  shows "moral p \<or> ceremonial p \<or> judicial p"
  using assms by blast

lemma a_motive_for_observance_is_not_a_fourth_kind_of_precept:
  fixes supportsObservance imposesDuty precept :: "'p \<Rightarrow> bool"
    and testimony :: "'p"
  assumes "supportsObservance testimony"
    "\<not> imposesDuty testimony"
    "\<forall> x. precept x \<longrightarrow> imposesDuty x"
  shows "supportsObservance testimony \<and> \<not> precept testimony"
  using assms by blast

lemma temporal_rewards_can_direct_learners_to_a_further_end:
  fixes desiresReward motivated directedToGod rewardUsedAsMeans :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "desiresReward learner"
    "rewardUsedAsMeans learner"
    "\<forall> x. desiresReward x \<longrightarrow> motivated x"
    "\<forall> x. motivated x \<longrightarrow> rewardUsedAsMeans x \<longrightarrow> directedToGod x"
  shows "directedToGod learner"
  using assms by blast

end
