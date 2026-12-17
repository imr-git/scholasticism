theory Moral_Virtue_Division
  imports Moral_Intellectual_Virtues
begin

lemma inclination_sets_moral_virtue_apart:
  fixes moral inclines appetite speculative :: "'h \<Rightarrow> bool"
    and science :: "'h"
  assumes "\<forall> h. moral h \<longrightarrow> inclines h"
    "\<forall> h. inclines h \<longrightarrow> appetite h"
    "speculative science"
    "\<forall> h. speculative h \<longrightarrow> \<not> appetite h"
  shows "\<not> moral science"
  using assms by blast

lemma resistant_appetite_defeats_intellectual_sufficiency:
  fixes knowsRule resists choosesWell :: "'a \<Rightarrow> bool"
    and agent :: "'a"
  assumes "knowsRule agent"
    "resists agent"
    "\<forall> x. resists x \<longrightarrow> \<not> choosesWell x"
  shows "\<not> (\<forall> x. knowsRule x \<longrightarrow> choosesWell x)"
  using assms by blast

lemma two_principles_classify_human_virtue:
  fixes virtue :: "'h \<Rightarrow> bool"
    and faculty :: "'h \<Rightarrow> 'p"
    and reason appetite :: "'p"
    and intellectual moral :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "virtue h"
    "\<forall> v. virtue v \<longrightarrow> faculty v = reason \<or> faculty v = appetite"
    "\<forall> v. faculty v = reason \<longrightarrow> intellectual v"
    "\<forall> v. faculty v = appetite \<longrightarrow> moral v"
  shows "intellectual h \<or> moral h"
  using assms by blast

lemma good_choice_requires_prudence_and_first_principles:
  fixes moral choosesWell judgesMeans prudent graspsPrinciples :: "'a \<Rightarrow> bool"
    and agent :: "'a"
  assumes "moral agent"
    "\<forall> x. moral x \<longrightarrow> choosesWell x"
    "\<forall> x. choosesWell x \<longrightarrow> judgesMeans x"
    "\<forall> x. judgesMeans x \<longrightarrow> prudent x"
    "\<forall> x. prudent x \<longrightarrow> graspsPrinciples x"
  shows "prudent agent \<and> graspsPrinciples agent"
  using assms by blast

lemma practical_reason_requires_well_disposed_ends:
  fixes prudent habituallyJudgesParticulars habituallyRightEnd moral :: "'a \<Rightarrow> bool"
    and agent :: "'a"
  assumes "prudent agent"
    "\<forall> x. prudent x \<longrightarrow> habituallyJudgesParticulars x"
    "\<forall> x. habituallyJudgesParticulars x \<longrightarrow> habituallyRightEnd x"
    "\<forall> x. habituallyRightEnd x \<longrightarrow> moral x"
  shows "moral agent"
  using assms by blast

end
