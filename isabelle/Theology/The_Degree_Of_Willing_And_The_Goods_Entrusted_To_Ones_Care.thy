theory The_Degree_Of_Willing_And_The_Goods_Entrusted_To_Ones_Care
  imports Moral_Sin_Gravity
begin

lemma the_selected_end_can_aggravate_fault_even_when_the_degree_of_resolve_is_the_same:
  shows "\<exists> resolve goalDisorder assessment :: bool \<Rightarrow> nat.
    resolve True = resolve False \<and> goalDisorder False < goalDisorder True \<and>
    assessment False < assessment True \<and> (\<forall> a. assessment a = resolve a + goalDisorder a)"
  apply (rule exI[where x="\<lambda>_. 1"])
  apply (rule exI[where x="\<lambda>a. if a then 2 else 1"])
  apply (rule exI[where x="\<lambda>a. 1 + (if a then 2 else 1)"])
  by simp

lemma the_priority_in_comparing_self_and_neighbor_can_reverse_between_ones_possessions_and_entrusted_goods:
  fixes selfHarm otherHarm :: "'g \<Rightarrow> nat"
  assumes "selfHarm property < otherHarm property" "otherHarm entrusted < selfHarm entrusted"
  shows "property \<noteq> entrusted \<and> \<not> (\<forall> g. selfHarm g \<le> otherHarm g) \<and> \<not> (\<forall> g. otherHarm g \<le> selfHarm g)"
  using assms by (metis less_asym not_less)

end
