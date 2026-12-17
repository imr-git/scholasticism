theory Order_Of_Passions_And_Habits
  imports Moral_Delight_Value Moral_Habit_Subjects
begin

lemma excluding_two_universal_verdicts_about_delight_takes_two_witnesses:
  fixes rests :: "'a \<Rightarrow> 'g \<Rightarrow> bool" and fitting apparent :: "'g \<Rightarrow> bool" and good evil :: "'a \<Rightarrow> bool"
    and virtuous illusory :: "'a" and right misleading :: "'g"
  assumes first: "rests virtuous right" and ordered: "fitting right" and worth: "\<forall>x g. rests x g \<longrightarrow> fitting g \<longrightarrow> good x"
    and seems: "apparent misleading" and unfit: "\<not> fitting misleading" and second: "rests illusory misleading"
    and necessary: "\<forall>x g. good x \<longrightarrow> rests x g \<longrightarrow> fitting g" and opposed: "\<And>x. good x \<Longrightarrow> \<not> evil x"
  shows "(\<not> (\<forall>x. evil x)) \<and> (\<not> (\<forall>x. good x))"
proof -
  have affirmative: "\<exists>x. good x" by (rule good_delight_in_a_virtuous_operation[where restsIn=rests and conforms=fitting
    and morallyGood=good and a=virtuous and virtue=right, OF first ordered worth])
  have negative: "apparent misleading \<and> \<not> good illusory" by (rule apparent_good_does_not_ensure_unqualified_goodness[
    where restsIn=rests and seemsFitting=apparent and fitting=fitting and whollyGood=good and a=illusory and g=misleading, OF seems unfit second necessary])
  show ?thesis using affirmative negative opposed by blast
qed

lemma treating_the_powers_leaves_habits_as_the_remaining_intrinsic_principles:
  fixes intrinsic faculty habit treated :: "'e \<Rightarrow> bool"
  assumes "\<And>e. intrinsic e \<Longrightarrow> faculty e \<or> habit e" "\<And>e. faculty e \<Longrightarrow> treated e"
  shows "\<forall>e. intrinsic e \<longrightarrow> \<not> treated e \<longrightarrow> habit e" using assms by blast

lemma a_new_inquiry_about_a_habit_can_have_an_already_treated_power_as_its_subject:
  fixes operative :: "'h \<Rightarrow> bool" and proximate faculty treated :: "'p \<Rightarrow> bool" and in_subject :: "'h \<Rightarrow> 'p \<Rightarrow> bool" and h :: "'h"
  assumes operation: "operative h" and principle: "\<forall>x. operative x \<longrightarrow> (\<exists>p. proximate p \<and> in_subject x p)"
    and power_of_soul: "\<forall>p. proximate p \<longrightarrow> faculty p" and prior: "\<And>p. faculty p \<Longrightarrow> treated p"
  shows "\<exists>p. faculty p \<and> in_subject h p \<and> treated p"
proof -
  have subject: "\<exists>p. faculty p \<and> in_subject h p" by (rule operative_habits_in_powers_of_soul[where operative=operative
    and proximate=proximate and powerOfSoul=faculty and inSubject=in_subject and h=h, OF operation principle power_of_soul])
  show ?thesis using subject prior by blast
qed

end
