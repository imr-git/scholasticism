theory Charity_And_Loving
  imports Charity_And_Order
begin

lemma loving_can_be_exercised_without_being_loved_in_return:
  fixes loves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and mother child :: "'p"
  assumes "loves mother child"
    "\<not> loves child mother"
  shows "\<not> (\<forall> a b. loves a b \<longrightarrow> loves b a)"
  using assms by blast

lemma benevolence_without_affective_union_does_not_suffice_for_the_act_of_love:
  fixes wishesWell united charitableLove :: "'p \<Rightarrow> bool"
    and stranger :: "'p"
  assumes "wishesWell stranger"
    "\<not> united stranger"
    "\<forall> p. charitableLove p \<longrightarrow> united p"
  shows "wishesWell stranger \<and> \<not> charitableLove stranger"
  using assms by blast

lemma a_benefit_can_dispose_the_lover_without_causing_divine_goodness:
  fixes disposesLover sourceOfDivineGoodness :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "disposesLover gift"
    "\<not> sourceOfDivineGoodness gift"
  shows "\<not> (\<forall> g. disposesLover g \<longrightarrow> sourceOfDivineGoodness g)"
  using assms by blast

lemma knowing_a_cause_through_effects_allows_direct_love_of_the_cause:
  fixes learnsThroughEffect lovesGodDirectly :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "learnsThroughEffect pilgrim"
    "lovesGodDirectly pilgrim"
  shows "\<not> (\<forall> p. learnsThroughEffect p \<longrightarrow> \<not> lovesGodDirectly p)"
  using assms by blast

lemma wholehearted_finite_love_does_not_exhaust_divine_lovableness:
  assumes whole: "wholehearted act" and creature: "finiteL act"
    and finitude: "\<forall>a. finiteL a \<longrightarrow> \<not> infiniteMeasure a"
    and divine: "\<forall>a. exhausts a \<longrightarrow> infiniteMeasure a"
  shows "wholehearted act \<and> \<not> exhausts act"
proof
  show "wholehearted act" by (rule whole)
  show "\<not> exhausts act"
    using creature finitude divine by (rule finite_love_cannot_exhaust_an_infinitely_lovable_object)
qed

lemma approaching_the_measure_of_love_cannot_class_as_overshooting_it:
  fixes nearerRule improves overshoots :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "nearerRule second first"
    "\<forall> a b. nearerRule a b \<longrightarrow> improves a b"
    "\<forall> a b. improves a b \<longrightarrow> \<not> overshoots a b"
  shows "\<not> overshoots second first"
  using assms by blast

lemma greater_reach_in_enemy_love_and_greater_intensity_in_friendship_can_coexist:
  fixes reachesFurther moreIntense :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and enemyLove friendLove :: "'a"
  assumes "reachesFurther enemyLove friendLove"
    "moreIntense friendLove enemyLove"
    "\<forall> x y. moreIntense x y \<longrightarrow> \<not> moreIntense y x"
  shows "\<not> (\<forall> x y. reachesFurther x y \<longrightarrow> moreIntense x y)"
  using assms by blast

lemma love_of_neighbor_for_gods_sake_executes_the_command_of_divine_love:
  fixes lovesNeighborForGod lovesGod lovesNeighbor :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "lovesNeighborForGod person"
    "\<forall> p. lovesNeighborForGod p \<longrightarrow> lovesGod p"
    "\<forall> p. lovesNeighborForGod p \<longrightarrow> lovesNeighbor p"
  shows "lovesGod person \<and> lovesNeighbor person"
  using assms by blast

end
