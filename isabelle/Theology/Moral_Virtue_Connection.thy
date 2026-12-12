theory Moral_Virtue_Connection
  imports Moral_Virtue_Mean
begin

lemma perfect_moral_virtues_are_connected_through_prudence:
  fixes hasPerfect rightEnd :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and prudent :: "'a \<Rightarrow> bool"
    and agent :: "'a"
    and v :: "'v"
  assumes "hasPerfect agent v"
    "\<forall> x u. hasPerfect x u \<longrightarrow> prudent x"
    "\<forall> x. prudent x \<longrightarrow> (\<forall> u. rightEnd x u)"
    "\<forall> x u. prudent x \<longrightarrow> rightEnd x u \<longrightarrow> hasPerfect x u"
  shows "\<forall> u. hasPerfect agent u"
  using assms by blast

lemma the_completely_virtuous_end_requires_charity:
  fixes infusedMoral infusedPrudence rightUltimate charity :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "infusedMoral a"
    "\<forall> x. infusedMoral x \<longrightarrow> infusedPrudence x"
    "\<forall> x. infusedPrudence x \<longrightarrow> rightUltimate x"
    "\<forall> x. rightUltimate x \<longrightarrow> charity x"
  shows "charity a"
  using assms by blast

lemma charity_is_accompanied_by_operative_habits:
  fixes charity :: "'a \<Rightarrow> bool"
    and ordered :: "'a \<Rightarrow> 'w \<Rightarrow> bool"
    and equipped :: "'a \<Rightarrow> 'w \<Rightarrow> 'h \<Rightarrow> bool"
    and a :: "'a"
  assumes "charity a"
    "\<forall> x. charity x \<longrightarrow> (\<forall> w. ordered x w)"
    "\<forall> x w. ordered x w \<longrightarrow> (\<exists> h. equipped x w h)"
  shows "\<forall> w. \<exists> h. equipped a w h"
  using assms by blast

lemma unformed_faith_lacks_the_perfection_of_virtue:
  fixes assents charity rightlyWills formed :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "assents a"
    "\<not> charity a"
    "\<forall> x. formed x \<longrightarrow> rightlyWills x"
    "\<forall> x. rightlyWills x \<longrightarrow> charity x"
  shows "assents a \<and> \<not> formed a"
  using assms by blast

lemma friendship_with_god_presupposes_faith_and_hope_in_this_life:
  fixes charity fellowship believes hopes :: "'a \<Rightarrow> bool"
    and wayfarer :: "'a"
  assumes "charity wayfarer"
    "\<forall> x. charity x \<longrightarrow> fellowship x"
    "\<forall> x. fellowship x \<longrightarrow> believes x"
    "\<forall> x. fellowship x \<longrightarrow> hopes x"
  shows "believes wayfarer \<and> hopes wayfarer"
  using assms by blast

end
