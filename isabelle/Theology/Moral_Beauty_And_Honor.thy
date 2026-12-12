theory Moral_Beauty_And_Honor
  imports Shame_And_Reproach
begin

lemma virtue_can_be_called_honorable_through_the_excellence_it_realizes:
  fixes displaysVirtue displaysExcellence worthyOfHonor :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "displaysVirtue act"
    "\<forall> a. displaysVirtue a \<longrightarrow> displaysExcellence a"
    "\<forall> a. displaysExcellence a \<longrightarrow> worthyOfHonor a"
  shows "worthyOfHonor act"
  using assms by blast

lemma rational_proportion_and_clarity_ground_the_analogy_of_spiritual_beauty:
  fixes reasonOrders radiatesReason proportionateClear spirituallyBeautiful :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "reasonOrders act"
    "radiatesReason act"
    "\<forall> a. reasonOrders a \<longrightarrow> radiatesReason a \<longrightarrow> proportionateClear a"
    "\<forall> a. proportionateClear a \<longrightarrow> spirituallyBeautiful a"
  shows "spirituallyBeautiful act"
  using assms by blast

lemma honorable_and_pleasant_can_coincide_without_being_coextensive:
  fixes honorable pleasant :: "'a \<Rightarrow> bool"
    and disorderedDelight :: "'a"
  assumes "pleasant disorderedDelight"
    "\<not> honorable disorderedDelight"
    "\<forall> a. honorable a \<longrightarrow> pleasant a"
  shows "(\<forall> a. honorable a \<longrightarrow> pleasant a) \<and> \<not> (\<forall> a. pleasant a \<longrightarrow> honorable a)"
  using assms by blast

lemma moral_beauty_can_be_integral_to_temperance_as_a_condition:
  fixes temperate lovesMoralBeauty rejectsDeformity :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "temperate act"
    "\<forall> a. temperate a \<longrightarrow> lovesMoralBeauty a"
    "\<forall> a. lovesMoralBeauty a \<longrightarrow> rejectsDeformity a"
  shows "rejectsDeformity act"
  using assms by blast

end
