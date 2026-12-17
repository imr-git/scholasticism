theory Sobriety_Of_Judgment_And_The_Object_That_Can_Impede_The_Exercise_Of_Reason_Disputed
  imports The_Attractiveness_Of_An_End_And_Gregorys_Kinds_Of_Consequent_Disorder_Disputed
begin

lemma pauls_use_of_sobriety_for_judgment_establishes_a_general_use_beyond_beverages:
  fixes measured concernsIntoxicants strictSobriety :: "'a \<Rightarrow> bool"
    and actOfJudging :: "'a"
  assumes "measured actOfJudging"
    "\<not> concernsIntoxicants actOfJudging"
    "\<forall> a. strictSobriety a \<longrightarrow> concernsIntoxicants a"
  shows "\<exists> a. measured a \<and> \<not> strictSobriety a"
  by (rule moderation_in_general_outreaches_temperance_in_its_strict_matter[where judgmentAct=actOfJudging and measured=measured and concernsStrongestAttractions=concernsIntoxicants and strictTemperance=strictSobriety]) (use assms in auto)+

lemma wisdom_eights_cardinal_list_can_use_sobriety_for_temperance_generally:
  fixes underTemperance calledSober concernsDrink :: "'a \<Rightarrow> bool"
    and foodChoice :: "'a"
  assumes "underTemperance foodChoice \<and> \<not> concernsDrink foodChoice"
    "\<forall> a. underTemperance a \<longrightarrow> calledSober a"
  shows "\<exists> a. calledSober a \<and> \<not> concernsDrink a"
  using assms by blast

lemma the_admonitions_to_live_and_dress_soberly_show_that_the_word_for_measure_is_used_in_many_kinds_of_conduct:
  fixes calledSober exterior :: "'a \<Rightarrow> bool"
    and inward outward :: "'a"
  assumes "calledSober inward \<and> \<not> exterior inward"
    "calledSober outward \<and> exterior outward"
  shows "(\<exists> a. calledSober a \<and> \<not> exterior a) \<and> (\<exists> a. calledSober a \<and> exterior a)"
  using assms by blast

lemma sirachs_reference_to_a_measured_drink_does_not_require_every_beverage_to_be_the_proper_matter_of_special_sobriety:
  fixes beverage canIntoxicate strictMatter :: "'g \<Rightarrow> bool"
    and water :: "'g"
  assumes "beverage water"
    "\<not> canIntoxicate water"
    "\<forall> g. strictMatter g \<longrightarrow> canIntoxicate g"
  shows "\<exists> g. beverage g \<and> \<not> strictMatter g"
  by (rule sobriety_in_its_special_sense_is_limited_by_the_drinks_capacity_to_impair[where water=water and drink=beverage and mayIntoxicate=canIntoxicate and specialMatter=strictMatter]) (use assms in auto)+

lemma the_psalms_figurative_cup_can_illuminate_sobriety_in_wisdom_without_identifying_it_as_a_material_drink:
  fixes analogousInAttraction :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and wisdom drink :: "'a"
  assumes "analogousInAttraction wisdom drink"
    "wisdom \<noteq> drink"
  shows "\<not> (\<forall> x y. analogousInAttraction x y \<longrightarrow> x = y)"
  using assms by blast

lemma a_common_need_for_measure_can_give_temperance_the_wider_name_while_impairment_of_reason_makes_one_matter_special:
  fixes intoxicates impedesReason specialMeasure :: "'g \<Rightarrow> bool"
    and wine :: "'g"
  assumes "intoxicates wine"
    "\<forall> g. intoxicates g \<longrightarrow> impedesReason g"
    "\<forall> g. impedesReason g \<longrightarrow> specialMeasure g"
  shows "specialMeasure wine"
  by (rule an_impediment_to_reason_distinguishes_the_office_of_sobriety[where drink=wine and intoxicates=intoxicates and canImpedeReason=impedesReason and warrantsSpecialModeration=specialMeasure]) (use assms in auto)+

lemma universal_need_for_measure_does_not_make_every_object_one_in_which_measure_is_distinctively_necessary:
  fixes needsMeasure speciallyObstructs strictMatter :: "'g \<Rightarrow> bool"
    and neutralCase :: "'g"
  assumes "\<forall> g. needsMeasure g"
    "\<not> speciallyObstructs neutralCase"
    "\<forall> g. strictMatter g \<longrightarrow> speciallyObstructs g"
  shows "\<exists> g. needsMeasure g \<and> \<not> strictMatter g"
  using assms by blast

lemma the_shared_scope_of_abstinence_over_food_and_drink_excludes_a_further_virtue_only_if_the_same_matter_cannot_receive_a_further_formal_description:
  fixes governedGenerally governedSpecially :: "'g \<Rightarrow> bool"
    and drink :: "'g"
  assumes "governedGenerally drink"
    "\<forall> g. governedGenerally g \<longrightarrow> \<not> governedSpecially g"
  shows "\<not> governedSpecially drink"
  using assms by blast

lemma the_common_role_of_food_and_drink_in_nutrition_leaves_their_relations_to_judgment_distinguishable:
  fixes nourishes impedesJudgment :: "'g \<Rightarrow> bool"
    and food intoxicant :: "'g"
  assumes "nourishes food \<and> nourishes intoxicant"
    "\<not> impedesJudgment food \<and> impedesJudgment intoxicant"
  shows "(\<exists> g. nourishes g \<and> \<not> impedesJudgment g) \<and> (\<exists> g. nourishes g \<and> impedesJudgment g)"
  using assms by blast

lemma physical_variety_would_multiply_virtues_for_every_beverage_only_if_moral_classification_were_injective_in_physical_kind:
  fixes moralGround :: "'g \<Rightarrow> 'm"
    and first second :: "'g"
  assumes "first \<noteq> second"
    "moralGround first = moralGround second"
  shows "\<not> (\<forall> x y. moralGround x = moralGround y \<longrightarrow> x = y)"
  using assms by blast

lemma macrobiuss_specific_part_is_sobriety_under_the_earlier_classification_of_temperance: "Sobriety_Of_Drink \<noteq> Abstinence_Of_Food \<and> temperate_relation Sobriety_Of_Drink = Temperate_Species \<and> temperate_relation Abstinence_Of_Food = Temperate_Species"
  by simp

lemma common_absorption_in_pleasure_and_the_special_impediment_of_intoxication_are_distinct_grounds_for_regulating_a_drink:
  fixes attractsAttention intoxicates impedesReason callsForSpecialMeasure :: "'g \<Rightarrow> bool"
    and drink :: "'g"
  assumes "attractsAttention drink"
    "intoxicates drink"
    "\<forall> g. intoxicates g \<longrightarrow> impedesReason g"
    "\<forall> g. impedesReason g \<longrightarrow> callsForSpecialMeasure g"
  shows "attractsAttention drink \<and> callsForSpecialMeasure drink"
proof
  show "attractsAttention drink" using assms(1) .
  show "callsForSpecialMeasure drink" by (rule an_impediment_to_reason_distinguishes_the_office_of_sobriety[where intoxicates=intoxicates and canImpedeReason=impedesReason]) (use assms in auto)+
qed

lemma a_shared_nutritional_role_does_not_settle_a_distinction_that_is_specified_by_a_moral_impediment:
  fixes nutritionalClass :: "'g \<Rightarrow> 'm"
    and obstacleToReason :: "'g \<Rightarrow> 'm"
    and food drink :: "'g"
  assumes "nutritionalClass food = nutritionalClass drink"
    "obstacleToReason food \<noteq> obstacleToReason drink"
  shows "\<not> (\<forall> x y. nutritionalClass x = nutritionalClass y \<longrightarrow> obstacleToReason x = obstacleToReason y)"
  using assms by blast

lemma different_beverages_with_the_same_relevant_impediment_have_the_same_moral_class_by_that_ground:
  fixes impediment :: "'g \<Rightarrow> 'm"
    and governingVirtue :: "'m \<Rightarrow> 'v"
    and first second :: "'g"
  assumes "impediment first = impediment second"
  shows "governingVirtue (impediment first) = governingVirtue (impediment second)"
  using assms by simp

end
