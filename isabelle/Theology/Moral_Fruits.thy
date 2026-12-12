theory Moral_Fruits
  imports Moral_Beatitudes
begin

lemma a_spiritual_fruit_is_an_operation_of_its_principle:
  fixes producedBySpirit fitting delightful finalAct fruit :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "producedBySpirit a \<and> fitting a \<and> finalAct a"
    "\<forall> x. fitting x \<longrightarrow> delightful x"
    "\<forall> x. producedBySpirit x \<longrightarrow> finalAct x \<longrightarrow> delightful x \<longrightarrow> fruit x"
  shows "fruit a"
  using assms by blast

lemma beatitudes_are_fruits_though_the_converse_fails:
  fixes fruitfulWork excellent :: "'a \<Rightarrow> bool"
    and ordinary :: "'a"
  assumes "fruitfulWork ordinary"
    "\<not> excellent ordinary"
  shows "(\<forall> a. fruitfulWork a \<and> excellent a \<longrightarrow> fruitfulWork a) \<and> \<not> (\<forall> a. fruitfulWork a \<longrightarrow> fruitfulWork a \<and> excellent a)"
  using assms by blast

lemma fidelity_and_faith_order_different_relations:
  fixes keepsPledge submitsIntellect ordersNeighbor ordersToGod :: "'a \<Rightarrow> bool"
    and promise belief :: "'a"
  assumes "keepsPledge promise"
    "submitsIntellect belief"
    "\<forall> x. keepsPledge x \<longrightarrow> ordersNeighbor x"
    "\<forall> x. submitsIntellect x \<longrightarrow> ordersToGod x"
  shows "ordersNeighbor promise \<and> ordersToGod belief"
  using assms by blast

lemma a_work_cannot_follow_both_opposed_orders_in_the_same_respect:
  fixes spiritFruit fleshly turnsUp turnsAway :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "spiritFruit a"
    "\<forall> x. spiritFruit x \<longrightarrow> turnsUp x"
    "\<forall> x. fleshly x \<longrightarrow> turnsAway x"
    "\<forall> x. turnsUp x \<longrightarrow> \<not> turnsAway x"
  shows "\<not> fleshly a"
  using assms by blast

end
