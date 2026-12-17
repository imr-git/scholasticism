theory Moral_Virtue_Comparisons
  imports Moral_Virtue_Connection
begin

lemma sharing_a_target_allows_unequal_readiness:
  fixes target :: "'a \<Rightarrow> 't"
    and readiness :: "'a \<Rightarrow> 'r"
    and a b :: "'a"
  assumes "target a = target b"
    "readiness a \<noteq> readiness b"
  shows "\<not> (\<forall> x y. target x = target y \<longrightarrow> readiness x = readiness y)"
  using assms by blast

lemma common_prudence_does_not_equalize_facility:
  fixes ruleOf :: "'h \<Rightarrow> 'r"
    and inclination :: "'h \<Rightarrow> 'd"
    and a b :: "'h"
    and prudence :: "'r"
  assumes "ruleOf a = prudence"
    "ruleOf b = prudence"
    "inclination a \<noteq> inclination b"
  shows "ruleOf a = ruleOf b \<and> inclination a \<noteq> inclination b"
  using assms by metis

lemma dignity_and_motivation_give_different_comparisons:
  fixes higherObject movesToUse betterHabit betterForAct :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and intellectual moral :: "'h"
  assumes "higherObject intellectual moral"
    "movesToUse moral intellectual"
    "\<forall> x y. higherObject x y \<longrightarrow> betterHabit x y"
    "\<forall> x y. movesToUse x y \<longrightarrow> betterForAct x y"
  shows "betterHabit intellectual moral \<and> betterForAct moral intellectual"
  using assms by blast

lemma justice_precedes_temperance_in_the_comparison_of_moral_virtues:
  fixes perfectsWill rendersDue governsPassions :: "'h \<Rightarrow> bool"
    and outranks :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and justice temperance :: "'h"
  assumes "perfectsWill justice"
    "rendersDue justice"
    "governsPassions temperance"
    "\<forall> x y. perfectsWill x \<longrightarrow> rendersDue x \<longrightarrow> governsPassions y \<longrightarrow> outranks x y"
  shows "outranks justice temperance"
  using assms by blast

lemma wisdom_judges_by_the_highest_cause:
  fixes objectOf :: "'h \<Rightarrow> 'c"
    and higher :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and governs :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and wisdom :: "'h"
    and lowerScience :: "'h"
  assumes "higher (objectOf wisdom) (objectOf lowerScience)"
    "\<forall> x y. higher (objectOf x) (objectOf y) \<longrightarrow> governs x y"
  shows "governs wisdom lowerScience"
  using assms by blast

lemma charity_is_nearer_to_the_object_held_in_common:
  fixes unites distant :: "'v \<Rightarrow> bool"
    and superior :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity faith hope :: "'v"
  assumes "unites charity"
    "distant faith"
    "distant hope"
    "\<forall> x y. unites x \<longrightarrow> distant y \<longrightarrow> superior x y"
  shows "superior charity faith \<and> superior charity hope"
  using assms by blast

end
