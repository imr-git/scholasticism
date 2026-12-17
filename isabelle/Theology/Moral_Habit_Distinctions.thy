theory Moral_Habit_Distinctions
  imports Moral_Habit_Loss
begin

lemma many_habits_in_one_power:
  fixes subject :: "'h \<Rightarrow> 'p"
    and operation :: "'h \<Rightarrow> 'a"
    and h k :: "'h"
    and power :: "'p"
  assumes "subject h = power"
    "subject k = power"
    "operation h \<noteq> operation k"
  shows "subject h = subject k \<and> h \<noteq> k"
  using assms by metis

lemma formal_object_distinguishes_habits:
  fixes species :: "'h \<Rightarrow> 's"
    and characteristic :: "'s \<Rightarrow> 'g"
    and object :: "'h \<Rightarrow> 'g"
    and h k :: "'h"
  assumes "\<forall> x. object x = characteristic (species x)"
    "object h \<noteq> object k"
  shows "species h \<noteq> species k"
  using assms by metis

lemma virtue_and_vice_diverge_in_species:
  fixes species :: "'h \<Rightarrow> 's"
    and rationallyFitting :: "'s \<Rightarrow> bool"
    and virtue vice :: "'h"
  assumes "rationallyFitting (species virtue)"
    "\<not> rationallyFitting (species vice)"
  shows "species virtue \<noteq> species vice"
  using assms by metis

lemma unity_of_a_habit_despite_many_applications:
  fixes exercised :: "'a \<Rightarrow> bool"
    and aspect :: "'a \<Rightarrow> 'g"
    and oneAspect :: "'g"
    and x y :: "'a"
  assumes "\<forall> a. exercised a \<longrightarrow> aspect a = oneAspect"
    "exercised x"
    "exercised y"
    "x \<noteq> y"
  shows "x \<noteq> y \<and> aspect x = aspect y"
  using assms by metis

end
