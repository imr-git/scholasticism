theory Moral_Habit_Loss
  imports Moral_Habit_Growth
begin

lemma first_principles_resist_both_modes_of_loss:
  fixes loss subjectLost contrary :: "'h \<Rightarrow> bool"
    and firstPrinciples :: "'h"
  assumes "\<forall> h. loss h \<longrightarrow> subjectLost h \<or> contrary h"
    "\<not> subjectLost firstPrinciples"
    "\<not> contrary firstPrinciples"
  shows "\<not> loss firstPrinciples"
  using assms by blast

lemma diminution_is_on_the_way_to_loss:
  fixes opposed weaker lost overcome :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "opposed h"
    "\<not> overcome h"
    "\<forall> x. opposed x \<longrightarrow> \<not> overcome x \<longrightarrow> weaker x"
    "\<forall> x. lost x \<longrightarrow> overcome x"
  shows "weaker h \<and> \<not> lost h"
  using assms by blast

lemma disuse_removes_a_restraint:
  fixes disuse restraint contraryActive present decreased :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "disuse h"
    "present h"
    "\<forall> x. disuse x \<longrightarrow> \<not> restraint x"
    "\<forall> x. present x \<longrightarrow> \<not> restraint x \<longrightarrow> contraryActive x"
    "\<forall> x. contraryActive x \<longrightarrow> decreased x"
  shows "decreased h"
  using assms by blast

end
