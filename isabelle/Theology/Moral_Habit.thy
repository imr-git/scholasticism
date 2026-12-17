theory Moral_Habit
  imports Moral_Anger_Effects
begin

lemma habit_in_the_qualitative_sense:
  fixes habit disposition manner quality :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "\<forall> x. habit x \<longrightarrow> disposition x"
    "\<forall> x. disposition x \<longrightarrow> manner x"
    "\<forall> x. manner x \<longrightarrow> quality x"
    "habit h"
  shows "quality h"
  using assms by blast

lemma habit_assessed_against_nature:
  fixes habit fitting orderedToNature rightlyDisposed :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "\<forall> x. habit x \<longrightarrow> orderedToNature x"
    "\<forall> x. orderedToNature x \<longrightarrow> fitting x \<longrightarrow> rightlyDisposed x"
    "habit h"
    "fitting h"
  shows "rightlyDisposed h"
  using assms by blast

lemma habit_ordered_to_operation_through_nature:
  fixes ordered :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and disposition nature operation :: "'g"
  assumes "ordered disposition nature"
    "ordered nature operation"
    "\<forall> x y z. ordered x y \<longrightarrow> ordered y z \<longrightarrow> ordered x z"
  shows "ordered disposition operation"
  using assms by blast

lemma unique_determination_excludes_habitual_disposition:
  fixes can :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and admitsHabit :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<forall> s. admitsHabit s \<longrightarrow> (\<exists> a b. can s a \<and> can s b \<and> a \<noteq> b)"
    "\<forall> a b. can p a \<longrightarrow> can p b \<longrightarrow> a = b"
  shows "\<not> admitsHabit p"
  using assms by blast

end
