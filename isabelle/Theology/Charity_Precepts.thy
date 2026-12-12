theory Charity_Precepts
  imports Charity_And_Scandal
begin

lemma the_final_good_is_owed_in_its_own_right_and_ranks_before_a_means:
  fixes endInItself instrument :: "'g \<Rightarrow> bool"
    and priority :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and love observance :: "'g"
  assumes "endInItself love"
    "instrument observance"
    "\<forall> x y. endInItself x \<longrightarrow> instrument y \<longrightarrow> priority x y"
  shows "priority love observance"
  using assms by blast

datatype charity_precept = Love_God | Love_Neighbor

definition presented_precept :: "charity_precept \<Rightarrow> bool" where
  "presented_precept p \<longleftrightarrow> p = Love_God"

inductive in_teaching :: "charity_precept \<Rightarrow> bool" where
  stated: "presented_precept p \<Longrightarrow> in_teaching p"
| neighbor_from_god: "in_teaching Love_God \<Longrightarrow> in_teaching Love_Neighbor"

lemma a_consequence_of_a_precept_need_not_have_been_expressly_presented:
  "in_teaching Love_Neighbor \<and> \<not> presented_precept Love_Neighbor"
proof
  show "in_teaching Love_Neighbor"
    by (intro in_teaching.neighbor_from_god in_teaching.stated) (simp add: presented_precept_def)
  show "\<not> presented_precept Love_Neighbor" by (simp add: presented_precept_def)
qed

lemma two_precepts_cover_love_under_end_and_reference_to_the_end:
  fixes finalObject lovedForEnd commanded :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "finalObject person \<or> lovedForEnd person"
    "\<forall> p. finalObject p \<longrightarrow> commanded p"
    "\<forall> p. lovedForEnd p \<longrightarrow> commanded p"
  shows "commanded person"
  using assms by blast

lemma reserving_a_contrary_end_conflicts_with_wholehearted_final_love:
  fixes refersToGod reservedAgainst :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "reservedAgainst act"
    "\<forall> a. reservedAgainst a \<longrightarrow> \<not> refersToGod a"
  shows "\<not> (\<forall> a. refersToGod a)"
  using assms by blast

lemma different_scriptural_lists_can_converge_on_the_powers_of_one_person:
  fixes powerOfPerson :: "'p \<Rightarrow> bool"
    and referredTo :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and heart mind strength :: "'p"
    and god :: "'g"
  assumes "powerOfPerson heart \<and> powerOfPerson mind \<and> powerOfPerson strength"
    "\<forall> p. powerOfPerson p \<longrightarrow> referredTo p god"
  shows "referredTo heart god \<and> referredTo mind god \<and> referredTo strength god"
  using assms by blast

lemma an_agent_can_observe_a_precept_while_still_approaching_its_final_fulfillment:
  fixes orderedToEnd reachesEnd :: "'a \<Rightarrow> bool"
    and pilgrim :: "'a"
  assumes "orderedToEnd pilgrim"
    "\<not> reachesEnd pilgrim"
  shows "\<not> (\<forall> x. orderedToEnd x \<longrightarrow> reachesEnd x)"
  using assms by blast

lemma wishing_the_neighbor_good_for_the_neighbors_sake_fulfills_one_part_of_the_comparison:
  fixes goodFor :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and wishesFor :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool"
    and lover neighbor :: "'p"
    and good :: "'g"
  assumes "goodFor good neighbor"
    "\<forall> p g. goodFor g p \<longrightarrow> wishesFor lover p g"
  shows "\<exists> g. goodFor g neighbor \<and> wishesFor lover neighbor g"
  using assms by blast

lemma the_precept_of_a_virtuous_act_includes_its_constitutive_order:
  fixes underPrecept virtuousInMode rightlyOrdered :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "underPrecept act"
    "\<forall> a. underPrecept a \<longrightarrow> virtuousInMode a"
    "\<forall> a. virtuousInMode a \<longrightarrow> rightlyOrdered a"
  shows "rightlyOrdered act"
  using assms by blast

end
