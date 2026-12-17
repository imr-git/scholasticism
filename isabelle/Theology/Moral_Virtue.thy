theory Moral_Virtue
  imports Moral_Habit_Distinctions
begin

lemma human_virtue_perfects_rational_power_by_habit:
  fixes virtue :: "'h \<Rightarrow> bool"
    and perfects :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
    and rational :: "'p \<Rightarrow> bool"
    and habitual :: "'h \<Rightarrow> bool"
    and v :: "'h"
  assumes "virtue v"
    "\<forall> x. virtue x \<longrightarrow> (\<exists> p. rational p \<and> perfects x p)"
    "\<forall> x p. rational p \<longrightarrow> perfects x p \<longrightarrow> habitual x"
  shows "habitual v"
  using assms by blast

lemma human_virtue_is_operative:
  fixes facultyOf :: "'h \<Rightarrow> 'p"
    and rational operativePower :: "'p \<Rightarrow> bool"
    and operativeHabit :: "'h \<Rightarrow> bool"
    and v :: "'h"
  assumes "rational (facultyOf v)"
    "\<forall> p. rational p \<longrightarrow> operativePower p"
    "\<forall> h. operativePower (facultyOf h) \<longrightarrow> operativeHabit h"
  shows "operativeHabit v"
  using assms by blast

lemma evil_cannot_be_the_perfection_of_power:
  fixes full deficient evil :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "full act"
    "\<forall> x. full x \<longrightarrow> \<not> deficient x"
    "\<forall> x. evil x \<longrightarrow> deficient x"
  shows "\<not> evil act"
  using assms by blast

lemma infusion_clause_distinguishes_definition:
  fixes acquired infused goodOperative producedByGodWithoutPractice :: "'h \<Rightarrow> bool"
    and a i :: "'h"
  assumes "acquired a"
    "infused i"
    "\<forall> x. acquired x \<longrightarrow> goodOperative x \<and> \<not> producedByGodWithoutPractice x"
    "\<forall> x. infused x \<longrightarrow> goodOperative x \<and> producedByGodWithoutPractice x"
  shows "goodOperative a \<and> goodOperative i \<and> a \<noteq> i"
  using assms by metis

end
