theory Ordinary_Virtue_And_Readiness_For_Great_Expenditure
  imports Moral_Virtue_Connection
begin

lemma proficiency_in_separate_matters_does_not_by_itself_connect_them:
  "\<exists> practised inclined :: bool \<Rightarrow> bool. (\<forall> v. practised v \<longleftrightarrow> inclined v) \<and> inclined True \<and> \<not> inclined False"
  by (rule exI[where x="\<lambda>v. v = True"], rule exI[where x="\<lambda>v. v = True"], simp)

lemma firmness_without_moderation_cannot_meet_the_four_conditions:
  assumes "firm act" "\<not> moderate act"
  shows "firm act \<and> \<not> (discerning act \<and> upright act \<and> moderate act \<and> firm act)"
  using assms by simp

lemma good_choice_in_one_matter_and_the_ends_of_prudence_connect_the_perfections:
  fixes perfect chooses judges rightParticular rightEnd :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and prudent :: "'a \<Rightarrow> bool"
  assumes formed: "perfect agent given"
    and choice: "\<And>x v. perfect x v \<Longrightarrow> chooses x v"
    and means: "\<And>x v. chooses x v \<Longrightarrow> judges x v"
    and deliberation: "\<And>x v. judges x v \<Longrightarrow> prudent x"
    and scope: "\<And>x v. prudent x \<Longrightarrow> rightParticular x v"
    and principles: "\<And>x v. rightParticular x v \<Longrightarrow> rightEnd x v"
    and formation: "\<And>x v. prudent x \<Longrightarrow> rightEnd x v \<Longrightarrow> perfect x v"
  shows "\<forall>v. perfect agent v"
proof -
  have connection: "prudent x" if held: "perfect x v" for x v
  proof -
    have "prudent x \<and> rightParticular x v"
      apply (rule good_choice_requires_prudence_and_first_principles[where
        moral="\<lambda>a. perfect a v" and choosesWell="\<lambda>a. chooses a v" and judgesMeans="\<lambda>a. judges a v"])
      using held choice means deliberation scope by blast+
    then show ?thesis by simp
  qed
  have ends: "rightEnd x v" if prudent: "prudent x" for x v
    apply (rule practical_reason_requires_well_disposed_ends[where prudent=prudent and
      habituallyJudgesParticulars="\<lambda>a. rightParticular a v" and habituallyRightEnd="\<lambda>a. rightEnd a v"
      and moral="\<lambda>a. rightEnd a v" and agent=x])
    using prudent scope principles by blast+
  show ?thesis
    apply (rule perfect_moral_virtues_are_connected_through_prudence[where
      v=given and prudent=prudent and rightEnd=rightEnd])
    using formed connection ends formation by blast+
qed

lemma disorder_in_one_end_leaves_room_for_local_self_control_but_excludes_perfect_virtue:
  assumes "restrained anger" "\<not> requiredEnd desire"
    "prudent \<Longrightarrow> \<forall>v. requiredEnd v" "\<And>v. perfect v \<Longrightarrow> prudent"
  shows "restrained anger \<and> \<not> prudent \<and> (\<forall>v. \<not> perfect v)"
  using assms by blast

lemma readiness_for_magnificence_permits_a_later_acquisition:
  assumes "\<not> magnificent now"
    "\<And>s. accessible now s \<Longrightarrow> resources s \<Longrightarrow> exercised s \<Longrightarrow> magnificent s"
    "accessible now later" "resources later" "exercised later"
  shows "\<not> magnificent now \<and> magnificent later \<and> now \<noteq> later"
  using assms by blast

lemma a_common_first_principle_can_support_separately_possessed_sciences:
  "\<exists> principles first second :: bool \<Rightarrow> bool.
    (\<forall>x. first x \<longrightarrow> principles x) \<and> (\<forall>x. second x \<longrightarrow> principles x) \<and>
    (\<exists>x. first x \<and> \<not> second x) \<and> (\<exists>x. principles x \<and> \<not> first x)"
  by (rule exI[where x="\<lambda>_. True"], rule exI[where x="\<lambda>v. v = True"],
      rule exI[where x="\<lambda>v. v = False"], simp, rule conjI, rule exI[where x=True], simp, rule exI[where x=False], simp)

lemma a_correct_particular_judgment_is_compatible_with_lacking_the_principle_of_a_science:
  assumes "localVerdict" "\<not> accepts wholeAndPart" "geometer \<Longrightarrow> accepts wholeAndPart"
  shows "localVerdict \<and> \<not> geometer"
  using assms by blast

lemma good_practice_throughout_ordinary_life_establishes_habits_in_the_matters_it_repeatedly_supplies:
  assumes "\<And>v. ordinary v \<Longrightarrow> recurring v" "\<And>v. ordinary v \<Longrightarrow> practisedWell v"
    "\<And>v. recurring v \<Longrightarrow> practisedWell v \<Longrightarrow> acquired v" "\<not> acquired rare"
  shows "(\<forall>v. ordinary v \<longrightarrow> acquired v) \<and> \<not> ordinary rare"
  using assms by blast

end
