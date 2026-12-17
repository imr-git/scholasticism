theory Aquinas_TheLightOfGloryAndDegreesOfVision
  imports Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments Aquinas_SightInTheFleshAndIntellectualElevation
begin

lemma the_self_luminous_object_excludes_only_a_light_needed_to_make_that_object_visible:
  fixes vision :: "'kind"
    and needsCreatedLight needsObjectLit :: "'kind \<Rightarrow> bool"
  assumes "\<not> needsObjectLit vision"
    "\<forall> v. needsCreatedLight v \<longrightarrow> needsObjectLit v"
  shows "\<not> needsCreatedLight vision"
  using assms by auto

lemma an_intervening_representative_medium_would_exclude_the_immediacy_of_essential_vision:
  fixes act :: "'kind"
    and throughLight throughRepresentation immediate :: "'kind \<Rightarrow> bool"
  assumes "throughLight act"
    "\<forall> k. throughLight k \<longrightarrow> throughRepresentation k"
    "\<forall> k. throughRepresentation k \<longrightarrow> \<not> immediate k"
  shows "\<not> immediate act"
  using assms by auto

lemma a_species_for_which_the_light_was_natural_would_be_a_counterexample_to_the_universal_need_for_a_superadded_light:
  fixes created naturallyHasLight needsSuperaddition :: "'person \<Rightarrow> bool"
  assumes "\<exists> p. created p \<and> naturallyHasLight p"
    "\<forall> p. naturallyHasLight p \<longrightarrow> \<not> needsSuperaddition p"
  shows "\<not> (\<forall> p. created p \<longrightarrow> needsSuperaddition p)"
  using assms by auto

lemma the_psalm_locates_the_seers_vision_in_a_light_belonging_to_god:
  fixes singer :: "'person"
    and promisedVision seesInDivineLight :: "'person \<Rightarrow> bool"
  assumes "promisedVision singer"
    "\<forall> p. promisedVision p \<longrightarrow> seesInDivineLight p"
  shows "\<exists> p. promisedVision p \<and> seesInDivineLight p"
  using assms by auto

lemma the_disposition_for_a_supernatural_act_yields_a_participated_light_and_likeness_in_the_blessed:
  fixes created sees beyond likeGod :: "'person \<Rightarrow> bool"
    and gift light :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. created p \<longrightarrow> beyond p"
    "\<forall> p. sees p \<longrightarrow> beyond p \<longrightarrow> (\<exists> k. gift p k)"
    "\<forall> p k. gift p k \<longrightarrow> light p k"
    "\<forall> p k. light p k \<longrightarrow> likeGod p"
  shows "\<forall> p. created p \<longrightarrow> sees p \<longrightarrow> (\<exists> k. gift p k \<and> light p k \<and> likeGod p)"
  using vision_requires_superadded_light[OF assms(1,2,3)] assms(4) by blast

lemma the_gift_can_increase_the_seers_power_while_the_object_is_already_intelligible:
  fixes gift :: "'kind"
    and strengthens makesObjectIntelligible :: "'kind \<Rightarrow> bool"
  assumes "strengthens gift"
    "\<not> makesObjectIntelligible gift"
  shows "(\<exists> k. strengthens k) \<and> \<not> (\<forall> k. strengthens k \<longrightarrow> makesObjectIntelligible k)"
  using assms by auto

lemma a_medium_under_which_the_intellect_sees_is_consistent_with_an_immediate_object:
  fixes act :: "'kind"
    and underLight immediate interposedImage :: "'kind \<Rightarrow> bool"
  assumes "underLight act \<and> immediate act"
    "\<forall> k. immediate k \<longrightarrow> \<not> interposedImage k"
  shows "(\<exists> k. underLight k \<and> immediate k) \<and> \<not> (\<forall> k. underLight k \<longrightarrow> interposedImage k)"
  using assms by auto

lemma the_disposition_can_be_participated_by_a_creature_without_being_natural_to_it:
  fixes recipient :: "'person"
    and created divineByNature naturallyLuminous likeGod :: "'person \<Rightarrow> bool"
  assumes "created recipient \<and> likeGod recipient"
    "\<forall> p. naturallyLuminous p \<longrightarrow> divineByNature p"
    "\<forall> p. created p \<longrightarrow> \<not> divineByNature p"
  shows "likeGod recipient \<and> \<not> naturallyLuminous recipient"
  using assms by auto

lemma uniformity_of_the_object_gives_equal_vision_only_under_an_added_rule_for_the_subject:
  fixes first second :: "'person"
    and objectOf :: "'person \<Rightarrow> 'kind"
    and degree :: "'person \<Rightarrow> nat"
  assumes "objectOf first = objectOf second"
    "\<forall> x y. objectOf x = objectOf y \<longrightarrow> degree x = degree y"
  shows "degree first = degree second"
  using assms(1) assms(2)[rule_format, of first second] by blast

lemma the_augustinian_maxim_yields_uniform_clarity_if_every_intellectual_vision_of_one_thing_has_equal_depth:
  fixes first second :: "'person"
    and god :: "'kind"
    and understands :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and clarity :: "'person \<Rightarrow> nat"
  assumes "understands first god \<and> understands second god"
    "\<forall> x y k. understands x k \<longrightarrow> understands y k \<longrightarrow> clarity x = clarity y"
  shows "clarity first = clarity second"
  using assms(1) assms(2)[rule_format, where x=first and y=second and k=god] by blast

lemma the_objection_about_natural_angelic_superiority_requires_an_exhaustive_account_of_unequal_vision:
  fixes unequal varyingImages unequalFaculty differentNaturalRank contraryToPromise :: "bool"
  assumes "unequal \<longrightarrow> varyingImages \<or> unequalFaculty"
    "\<not> varyingImages"
    "unequalFaculty \<longrightarrow> differentNaturalRank"
    "differentNaturalRank \<longrightarrow> contraryToPromise"
  shows "unequal \<longrightarrow> contraryToPromise"
  using assms by auto

lemma uniform_vision_would_force_uniform_glory_on_the_joint_reading_of_john_and_paul:
  fixes first second :: "'person"
    and measureVision measureGlory :: "'person \<Rightarrow> nat"
  assumes "measureGlory first \<noteq> measureGlory second"
    "\<forall> x y. measureVision x = measureVision y \<longrightarrow> measureGlory x = measureGlory y"
  shows "measureVision first \<noteq> measureVision second"
  using assms(1) assms(2)[rule_format, of first second] by blast

lemma unequal_charity_yields_both_a_clearer_vision_and_a_greater_beatitude_under_the_stated_order:
  fixes first second :: "'person"
    and moreCharity moreDesire moreLight clearerVision happier :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "moreCharity first second"
    "\<forall> x y. moreCharity x y \<longrightarrow> moreDesire x y"
    "\<forall> x y. moreDesire x y \<longrightarrow> moreLight x y"
    "\<forall> x y. moreLight x y \<longrightarrow> clearerVision x y"
    "\<forall> x y. clearerVision x y \<longrightarrow> happier x y"
  shows "clearerVision first second \<and> happier first second"
  using charity_and_degrees_of_vision[OF assms(2,3,4)] assms(1,5) by blast

lemma two_knowers_may_see_the_same_object_as_it_is_without_equal_measures_of_vision:
  fixes first second :: "'person"
    and objectOf :: "'person \<Rightarrow> 'kind"
    and degree :: "'person \<Rightarrow> nat"
  assumes "objectOf first = objectOf second"
    "degree first \<noteq> degree second"
  shows "\<not> (\<forall> x y. objectOf x = objectOf y \<longrightarrow> degree x = degree y)"
  by (intro notI) (drule_tac x=first in spec, drule_tac x=second in spec, insert assms, blast)

lemma lombards_one_denarius_distinguishes_the_common_object_from_its_clarity_for_johns_two_seers:
  fixes first second :: "'person"
    and god :: "'kind"
    and objectOf :: "'person \<Rightarrow> 'kind"
    and clarity :: "'person \<Rightarrow> nat"
  assumes "\<forall> p. objectOf p = god"
    "clarity first < clarity second"
  shows "objectOf first = objectOf second \<and> \<not> (\<forall> p q. objectOf p = objectOf q \<longrightarrow> clarity p = clarity q)"
  using one_denarius_and_many_mansions_are_compatible_when_the_common_reward_is_enjoyed_in_unequal_degrees[where first=first and second=second and god=god and reward=objectOf and clarity=clarity, OF assms] .

lemma agreement_on_the_truth_of_a_judgment_does_not_require_identical_depth_of_understanding:
  fixes first second :: "'person"
    and judgesTruly :: "'person \<Rightarrow> bool"
    and depth :: "'person \<Rightarrow> nat"
  assumes "judgesTruly first \<and> judgesTruly second"
    "depth first \<noteq> depth second"
  shows "\<not> (\<forall> x y. judgesTruly x \<longrightarrow> judgesTruly y \<longrightarrow> depth x = depth y)"
  by (intro notI) (drule_tac x=first in spec, drule_tac x=second in spec, insert assms, blast)

lemma a_difference_in_the_glorified_faculty_suffices_even_when_the_object_presented_is_identical:
  fixes first second :: "'person"
    and objectOf :: "'person \<Rightarrow> 'kind"
    and light clarity :: "'person \<Rightarrow> nat"
  assumes "objectOf first = objectOf second"
    "light first < light second"
    "\<forall> x y. light x < light y \<longrightarrow> clarity x < clarity y"
  shows "objectOf first = objectOf second \<and> clarity first < clarity second"
  using assms(1,2) assms(3)[rule_format, of first second] by blast

end
