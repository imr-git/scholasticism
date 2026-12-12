theory Bodily_Attachment_The_Order_Of_Charity_And_The_Weight_Of_A_Choice
  imports Charity_And_Order
begin

lemma greater_attachment_to_a_bodily_good_can_coincide_with_less_grave_aversion_from_the_last_end:
  fixes attachment aversion gravity :: "'a \<Rightarrow> nat"
  assumes "attachment spiritual < attachment bodily" "aversion bodily < aversion spiritual"
    "aversion bodily < aversion spiritual \<Longrightarrow> gravity bodily < gravity spiritual"
  shows "(attachment spiritual < attachment bodily \<and> gravity bodily < gravity spiritual) \<and>
    \<not> (\<forall> x y. attachment x < attachment y \<longrightarrow> gravity x \<le> gravity y)" using assms by (meson not_less)

lemma a_neighbors_participation_in_the_final_good_orders_the_matched_comparison_with_ones_own_bodily_good:
  fixes wronged :: "'a \<Rightarrow> 'g" and personal derivative :: "'g \<Rightarrow> bool" and prior :: "'g \<Rightarrow> 'g \<Rightarrow> bool" and gravity :: "'a \<Rightarrow> nat"
  assumes "wronged bodily = ownBody \<and> wronged spiritual = neighbor" "personal neighbor" "derivative ownBody"
    "\<forall> x y. personal x \<longrightarrow> derivative y \<longrightarrow> prior x y"
    "prior (wronged spiritual) (wronged bodily) \<Longrightarrow> gravity bodily < gravity spiritual"
  shows "prior neighbor ownBody \<and> gravity bodily < gravity spiritual"
  using participation_in_person_has_priority_over_a_derived_bodily_good[where personal=personal and derivative=derivative and greaterGround=prior and spiritual=neighbor and bodily=ownBody] assms by metis

lemma greater_room_to_resist_can_increase_deliberate_responsibility_while_diligence_mitigates_an_unbidden_lapse:
  fixes sudden deliberate care capacity :: "'p \<Rightarrow> nat"
  assumes "care novice < care trained" "capacity novice < capacity trained"
    "\<forall> p q. care p < care q \<longrightarrow> sudden q < sudden p" "\<forall> p q. capacity p < capacity q \<longrightarrow> deliberate p < deliberate q"
  shows "(sudden trained < sudden novice \<and> deliberate novice < deliberate trained) \<and> \<not> (\<forall> p q. sudden p < sudden q \<longrightarrow> deliberate p \<le> deliberate q)"
  using assms by (meson not_less)

end
