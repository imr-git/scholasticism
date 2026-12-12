theory Moral_Human_Legislation
  imports Moral_Natural_Law
begin

lemma discipline_of_law_can_prepare_voluntary_habit:
  fixes initiallyRestrained repeatedGood preparedForHabit :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "initiallyRestrained a"
    "\<forall> x. initiallyRestrained x \<longrightarrow> repeatedGood x"
    "\<forall> x. repeatedGood x \<longrightarrow> preparedForHabit x"
  shows "preparedForHabit a"
  using assms by blast

lemma a_general_requirement_can_leave_several_determinations_open:
  fixes admissible selected :: "'s \<Rightarrow> bool"
    and x y :: "'s"
  assumes "admissible x \<and> admissible y"
    "selected x \<and> \<not> selected y"
  shows "x \<noteq> y \<and> \<not> (\<forall> s. admissible s \<longrightarrow> selected s)"
  using assms by metis

lemma legislative_qualities_follow_the_end_of_law:
  fixes removesHarm promotesGood clear supportsWelfare :: "'l \<Rightarrow> bool"
    and l :: "'l"
  assumes "removesHarm l \<and> promotesGood l \<and> clear l"
    "\<forall> x. removesHarm x \<longrightarrow> promotesGood x \<longrightarrow> clear x \<longrightarrow> supportsWelfare x"
  shows "supportsWelfare l"
  using assms by blast

lemma a_statute_can_be_divided_by_its_matter_despite_its_name:
  fixes matter :: "'l \<Rightarrow> 'a"
    and kind :: "'l \<Rightarrow> 'k"
    and x y :: "'l"
  assumes "matter x \<noteq> matter y"
    "\<forall> a b. kind a = kind b \<longrightarrow> matter a = matter b"
  shows "kind x \<noteq> kind y"
  using assms by blast

end
