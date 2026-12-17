theory Tithes_And_Support
  imports Offerings_And_First_Fruits
begin

lemma two_rates_can_meet_one_maintenance_requirement:
  "\<exists>r s :: nat. r \<noteq> s \<and> 10 \<le> 100 div r \<and> 10 \<le> 100 div s"
  by (intro exI[where x=10] exI[where x=5]) simp

lemma the_ground_of_maintenance_extends_beyond_agricultural_gain:
  fixes possessed temporalInKind liableForSupport :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. possessed g \<longrightarrow> temporalInKind g"
    "\<forall> g. temporalInKind g \<longrightarrow> liableForSupport g"
  shows "\<forall> g. possessed g \<longrightarrow> liableForSupport g"
  using assms by blast

lemma material_use_of_tithes_can_extend_beyond_the_holder_of_the_right:
  fixes holdsTitheRight mayUseProceeds :: "'p \<Rightarrow> bool"
    and layRecipient :: "'p"
  assumes "mayUseProceeds layRecipient"
    "\<not> holdsTitheRight layRecipient"
  shows "\<not> (\<forall> p. mayUseProceeds p \<longrightarrow> holdsTitheRight p)"
  using assms by blast

lemma a_cleric_can_owe_a_tithe_on_private_property_under_another_title:
  fixes heldByOffice heldPrivately liable :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and cleric :: "'p"
    and benefice inheritance :: "'g"
  assumes "heldByOffice cleric benefice"
    "heldPrivately cleric inheritance"
    "\<forall> p g. heldByOffice p g \<longrightarrow> \<not> liable p g"
    "\<forall> p g. heldPrivately p g \<longrightarrow> liable p g"
  shows "\<not> liable cleric benefice \<and> liable cleric inheritance"
  using assms by blast

end
