theory Aquinas_SupplementTheLightOfHeaven
  imports Aquinas_SupplementCessationOfCelestialMotion
begin

lemma a_purifying_fire_that_does_not_reach_heaven_excludes_heavenly_renewal_only_if_reaching_it_is_necessary:
  fixes heaven :: "'kind"
    and reached brightened :: "'kind \<Rightarrow> bool"
  assumes "\<not> reached heaven"
    "\<forall> k. brightened k \<longrightarrow> reached k"
  shows "\<not> brightened heaven"
  using assms by auto

lemma the_loss_of_a_common_effect_ends_two_causes_only_if_each_depends_on_continuing_to_produce_it:
  fixes generation motion light :: "bool"
  assumes "\<not> generation"
    "motion \<longrightarrow> generation"
    "light \<longrightarrow> generation"
  shows "\<not> motion \<and> \<not> light"
  using assms by auto

lemma an_invariance_objection_to_future_improvement_needs_a_symmetry_with_the_past_fall:
  fixes gains declined substantialChange :: "bool"
  assumes "gains \<longrightarrow> declined"
    "declined \<longrightarrow> substantialChange"
    "\<not> substantialChange"
  shows "\<not> gains"
  using assms by auto

lemma restoring_a_lost_equality_of_solar_and_lunar_brightness_would_make_the_original_moon_a_daylight_source:
  fixes moonBefore sunNow daylightThreshold :: "nat"
    and restoresLost :: "bool"
  assumes "restoresLost \<longrightarrow> moonBefore = sunNow"
    "daylightThreshold \<le> sunNow"
    "moonBefore < daylightThreshold"
  shows "\<not> restoresLost"
  using assms by auto

lemma freedom_from_needing_the_sun_rules_out_its_increase_only_if_every_human_use_is_a_need:
  fixes enhanced used needed :: "bool"
  assumes "\<not> needed"
    "enhanced \<longrightarrow> used"
    "used \<longrightarrow> needed"
  shows "\<not> enhanced"
  using assms by auto

lemma a_size_based_rule_about_instruments_excludes_a_small_beneficiary_only_on_that_measure_of_worth:
  fixes sky human :: "nat"
    and serves :: "bool"
  assumes "human < sky"
    "serves \<longrightarrow> sky \<le> human"
  shows "\<not> serves"
  using assms by auto

lemma the_literal_sevenfold_solar_measure_in_isaiah_exceeds_any_positive_present_brightness:
  fixes present futureLight :: "nat"
  assumes "0 < present"
    "futureLight = 7 * present"
  shows "present < futureLight"
  using assms by linarith

lemma improvement_of_heaven_requires_brightness_if_no_other_remaining_feature_can_supply_its_improvement:
  fixes heaven :: "'kind"
    and renewed improves brighter :: "'kind \<Rightarrow> bool"
  assumes "renewed heaven"
    "\<forall> k. renewed k \<longrightarrow> improves k"
    "improves heaven \<longrightarrow> brighter heaven"
  shows "brighter heaven"
  using assms by auto

lemma the_expectation_in_romans_applies_to_celestial_brightness_through_the_glosss_two_identifications:
  fixes sky :: "'kind"
    and groans awaits benefits brighter :: "'kind \<Rightarrow> bool"
  assumes "groans sky"
    "\<forall> k. groans k \<longrightarrow> awaits k"
    "\<forall> k. awaits k \<longrightarrow> benefits k"
    "benefits sky \<longrightarrow> brighter sky"
  shows "brighter sky"
  using assms by auto

lemma wisdom_manifested_in_created_beauty_selects_brightness_as_the_heavenly_feature_to_be_enhanced:
  fixes brightness :: "'kind"
    and displaysBeauty signOfWisdom enhanced :: "'kind \<Rightarrow> bool"
  assumes "displaysBeauty brightness"
    "\<forall> k. displaysBeauty k \<longrightarrow> signOfWisdom k"
    "\<forall> k. signOfWisdom k \<longrightarrow> enhanced k"
  shows "enhanced brightness"
  using assms by auto

lemma a_pure_subject_can_receive_a_divine_gift_without_undergoing_the_preparatory_cleansing_of_impurity:
  fixes heaven :: "'kind"
    and impure needsCleansing receivesGift :: "'kind \<Rightarrow> bool"
  assumes "\<not> impure heaven"
    "\<forall> k. needsCleansing k \<longrightarrow> impure k"
    "receivesGift heaven"
  shows "receivesGift heaven \<and> \<not> needsCleansing heaven"
  using assms by auto

lemma a_perfection_belonging_to_the_shining_body_can_remain_when_a_motion_ordered_to_generation_ceases:
  fixes light motion :: "'kind"
    and intrinsic remains :: "'kind \<Rightarrow> bool"
    and generates :: "bool"
  assumes "intrinsic light"
    "\<forall> k. intrinsic k \<longrightarrow> remains k"
    "remains motion \<longrightarrow> generates"
    "\<not> generates"
  shows "remains light \<and> \<not> remains motion"
  using assms by auto

lemma a_decline_in_human_benefit_can_leave_intrinsic_light_intact_while_a_later_supernatural_increase_is_real:
  shows "\<exists>(before::nat)(after::nat)(future::nat)(benefitBefore::nat)(benefitAfter::nat). before = after \<and> after < future \<and> benefitAfter < benefitBefore"
  by (rule exI[where x=1], rule exI[where x=1], rule exI[where x=2], rule exI[where x=1], rule exI[where x=0], simp)

lemma equal_benefit_from_lunar_and_solar_light_does_not_imply_equal_intrinsic_brightness:
  shows "\<exists>(moon::nat)(sun::nat)(moonBenefit::nat)(sunBenefit::nat). moon < sun \<and> moonBenefit = sunBenefit"
  by (rule exI[where x=1], rule exI[where x=2], simp)

lemma seeing_a_created_sign_can_be_a_use_even_when_the_intellect_has_no_need_of_it_for_vision_of_the_essence:
  fixes intellect eye :: "'kind"
    and seesEssence seesSign requiresSign :: "'kind \<Rightarrow> bool"
  assumes "seesEssence intellect \<and> \<not> requiresSign intellect"
    "\<not> seesEssence eye \<and> seesSign eye"
  shows "(\<exists> k. seesSign k \<and> \<not> seesEssence k) \<and> \<not> requiresSign intellect"
  using the_loss_of_nutritive_need_and_direct_intellectual_vision_leave_a_distinct_bodily_role_for_created_signs[where intellect=intellect and eye=eye and seesEssence=seesEssence and seesSign=seesSign and requiresSignForEssence=requiresSign, OF assms] by blast

lemma a_size_ranking_cannot_settle_an_order_of_ends_when_the_rational_principle_has_a_different_ranking:
  fixes sky human :: "'kind"
    and size excellence :: "'kind \<Rightarrow> nat"
  assumes "size human < size sky"
    "excellence sky < excellence human"
  shows "\<not> (\<forall> x y. size x < size y \<longrightarrow> excellence x < excellence y)"
  using assms by (metis less_asym)

end
