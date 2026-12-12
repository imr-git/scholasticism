theory Prudence_Counsel_And_Judgment
  imports Prudence_In_Communities
begin

lemma sound_counsel_qualifies_the_person_and_the_act_of_inquiry:
  fixes goodInquiry :: "'a \<Rightarrow> bool"
    and gives :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and goodAtCounsel :: "'h \<Rightarrow> bool"
    and habit :: "'h"
    and inquiry :: "'a"
  assumes "goodInquiry inquiry"
    "gives habit inquiry"
    "\<forall> h a. gives h a \<longrightarrow> goodInquiry a \<longrightarrow> goodAtCounsel h"
  shows "goodAtCounsel habit"
  using assms by blast

lemma counsel_and_command_have_distinct_proper_acts:
  fixes properAct :: "'v \<Rightarrow> 'a"
    and goodCounsel prudence :: "'v"
    and search command :: "'a"
  assumes "properAct goodCounsel = search"
    "properAct prudence = command"
    "search \<noteq> command"
  shows "goodCounsel \<noteq> prudence"
  using assms by metis

lemma finding_candidates_and_judging_between_them_can_come_apart:
  fixes counselsWell judgesWell :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "counselsWell person"
    "\<not> judgesWell person"
  shows "\<not> (\<forall> p. counselsWell p \<longrightarrow> judgesWell p)"
  using assms by blast

lemma an_exceptional_case_can_require_a_rule_higher_than_the_ordinary_one:
  fixes commonRuleApproves higherRuleApproves :: "'c \<Rightarrow> bool"
    and exceptional :: "'c"
  assumes "commonRuleApproves exceptional"
    "\<not> higherRuleApproves exceptional"
  shows "\<not> (\<forall> c. commonRuleApproves c \<longrightarrow> higherRuleApproves c)"
  using assms by blast

end
