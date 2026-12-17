theory Faith_Impenitence
  imports Faith_Blasphemy
begin

lemma contempt_can_remove_a_restraint_given_by_the_spirit:
  fixes restrains rejects :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and choiceUnrestrainedBy :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and gift :: "'g"
    and act :: "'a"
  assumes "restrains gift act"
    "rejects gift act"
    "\<forall> g a. restrains g a \<longrightarrow> rejects g a \<longrightarrow> choiceUnrestrainedBy a g"
  shows "\<exists> g. restrains g act \<and> choiceUnrestrainedBy act g"
  using assms by blast

lemma despair_and_presumption_remove_distinct_restraints:
  fixes removed :: "'f \<Rightarrow> 'r"
    and despair presumption :: "'f"
    and hope fear :: "'r"
  assumes "removed despair = hope"
    "removed presumption = fear"
    "hope \<noteq> fear"
  shows "despair \<noteq> presumption"
  using assms by metis

lemma removing_an_ordinary_remedy_leaves_extraordinary_healing_open:
  fixes ordinaryReturn remedyAvailable healedByGod :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "\<forall> x. ordinaryReturn x \<longrightarrow> remedyAvailable x"
    "\<not> remedyAvailable person"
    "healedByGod person"
  shows "\<not> ordinaryReturn person \<and> healedByGod person"
  using assms by blast

lemma a_first_act_cannot_issue_from_a_habit_formed_by_prior_acts:
  fixes fromAcquiredVice hadPriorActs contempt :: "'a \<Rightarrow> bool"
    and firstFault :: "'a"
  assumes "\<not> hadPriorActs firstFault"
    "\<forall> x. fromAcquiredVice x \<longrightarrow> hadPriorActs x"
    "contempt firstFault"
  shows "contempt firstFault \<and> \<not> fromAcquiredVice firstFault"
  using assms by blast

end
