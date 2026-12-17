theory Moral_Habit_Causes
  imports Moral_Habit_Subjects
begin

lemma natural_beginning_and_acquired_completion:
  fixes naturalAptitude beginning needsExercise complete :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "naturalAptitude p"
    "\<forall> x. naturalAptitude x \<longrightarrow> beginning x"
    "needsExercise p"
    "\<forall> x. complete x \<longrightarrow> \<not> needsExercise x"
  shows "beginning p \<and> \<not> complete p"
  using assms by blast

lemma repeated_acts_dispose_the_recipient:
  fixes moved repeated disposed stableHabit :: "'p \<Rightarrow> bool"
    and appetite :: "'p"
  assumes "moved appetite"
    "repeated appetite"
    "\<forall> x. moved x \<longrightarrow> repeated x \<longrightarrow> disposed x"
    "\<forall> x. disposed x \<longrightarrow> repeated x \<longrightarrow> stableHabit x"
  shows "stableHabit appetite"
  using assms by blast

lemma one_act_does_not_form_moral_virtue:
  fixes singleParticular settlesAll moralHabit :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "singleParticular a"
    "\<forall> x. singleParticular x \<longrightarrow> \<not> settlesAll x"
    "\<forall> x. moralHabit x \<longrightarrow> settlesAll x"
  shows "\<not> moralHabit a"
  using assms by blast

lemma supernatural_end_requires_infused_habits:
  fixes disposesTo :: "'h \<Rightarrow> 'e \<Rightarrow> bool"
    and exceedsEnd :: "'e \<Rightarrow> bool"
    and exceedsHabit infused :: "'h \<Rightarrow> bool"
    and h :: "'h"
    and blessedness :: "'e"
  assumes "disposesTo h blessedness"
    "exceedsEnd blessedness"
    "\<forall> x e. disposesTo x e \<longrightarrow> exceedsEnd e \<longrightarrow> exceedsHabit x"
    "\<forall> x. exceedsHabit x \<longrightarrow> infused x"
  shows "infused h"
  using assms by blast

end
