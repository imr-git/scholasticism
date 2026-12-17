theory Charity_And_Peace
  imports Charity_And_Joy
begin

definition charity_peace :: "bool \<Rightarrow> ('g \<Rightarrow> bool) \<Rightarrow> ('g \<Rightarrow> 'g \<Rightarrow> bool) \<Rightarrow> bool" where
  "charity_peace concord desires consistent \<longleftrightarrow>
    concord \<and> (\<forall>x y. desires x \<longrightarrow> desires y \<longrightarrow> consistent x y)"

lemma outward_concord_can_coexist_with_inward_conflict:
  assumes "concord" "desires a" "desires b" "\<not> consistent a b"
  shows "concord \<and> \<not> charity_peace concord desires consistent"
  using assms unfolding charity_peace_def by blast

lemma seeking_an_end_extends_to_removing_the_obstacles_to_it:
  fixes seeks :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and blocks :: "'o \<Rightarrow> 'g \<Rightarrow> bool"
    and wantsRemoved :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and person :: "'p"
    and endGood :: "'g"
    and obstruction :: "'o"
  assumes "seeks person endGood"
    "blocks obstruction endGood"
    "\<forall> p g obstacle. seeks p g \<longrightarrow> blocks obstacle g \<longrightarrow> wantsRemoved p obstacle"
  shows "wantsRemoved person obstruction"
  using assms by blast

lemma common_final_order_and_love_of_neighbor_supply_the_two_conditions_of_peace:
  assumes "concord" "\<And>x. desires x \<Longrightarrow> ordered x"
    "\<And>x y. ordered x \<Longrightarrow> ordered y \<Longrightarrow> consistent x y"
  shows "charity_peace concord desires consistent"
  using assms unfolding charity_peace_def by blast

lemma peace_can_be_the_act_of_the_same_habit_that_produces_love:
  fixes produces :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and follows sharedReason :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and charity :: "'v"
    and love peace :: "'a"
  assumes "produces charity love"
    "follows peace love"
    "sharedReason peace love"
    "\<forall> v a b. produces v a \<longrightarrow> follows b a \<longrightarrow> sharedReason b a \<longrightarrow> produces v b"
  shows "produces charity peace"
  using assms by (rule joy_can_proceed_from_the_habit_that_already_gives_love)

end
