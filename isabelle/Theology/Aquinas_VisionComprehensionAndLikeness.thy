theory Aquinas_VisionComprehensionAndLikeness
  imports Aquinas_DivineUniquenessAndIndivision
begin

lemma reading_the_patristic_exclusions_as_covering_every_created_vision_rules_out_any_such_witness:
  fixes created sees comprehensive :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. created p \<longrightarrow> \<not> comprehensive p"
    "\<forall> p. sees p \<longrightarrow> comprehensive p"
  shows "\<not> (\<exists> p. created p \<and> sees p)"
  using assms by auto

lemma the_objection_makes_all_infinity_an_obstacle_to_knowledge_of_the_subject:
  fixes god :: "'kind"
    and infinite knowable :: "'kind \<Rightarrow> bool"
  assumes "infinite god"
    "\<forall> k. infinite k \<longrightarrow> \<not> knowable k"
  shows "\<not> knowable god"
  using assms by auto

lemma reading_beyond_being_as_outside_the_whole_scope_of_intelligibility_yields_the_negative_conclusion:
  fixes god :: "'kind"
    and withinScope knowable :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. knowable k \<longrightarrow> withinScope k"
    "\<not> withinScope god"
  shows "\<not> knowable god"
  using assms by auto

lemma a_proportion_understood_as_a_fixed_ratio_would_exclude_vision_of_the_unbounded:
  fixes rational :: "'person"
    and vision relation ratio :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. vision p \<longrightarrow> relation p"
    "\<forall> p. relation p \<longrightarrow> ratio p"
    "\<not> ratio rational"
  shows "\<not> vision rational"
  using assms by auto

lemma the_johannine_promise_of_future_vision_excludes_a_universal_denial_of_created_vision:
  fixes beneficiary :: "'person"
    and created promised sees :: "'person \<Rightarrow> bool"
  assumes "created beneficiary \<and> promised beneficiary"
    "\<forall> p. promised p \<longrightarrow> sees p"
  shows "(\<exists> p. created p \<and> sees p) \<and> \<not> (\<forall> p. created p \<longrightarrow> \<not> sees p)"
  using assms by auto

lemma maximum_intelligibility_in_itself_does_not_guarantee_accessibility_to_each_ordinary_faculty:
  fixes sun :: "'kind"
    and intrinsicallyBright accessible :: "'kind \<Rightarrow> bool"
  assumes "intrinsicallyBright sun"
    "\<not> accessible sun"
  shows "\<not> (\<forall> k. intrinsicallyBright k \<longrightarrow> accessible k)"
  using assms by auto

lemma the_beatitude_argument_requires_both_attainment_and_identity_of_the_ultimate_object:
  fixes person god :: "'kind"
    and happyIn sees :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<exists> endObject. happyIn person endObject"
    "\<forall> k. happyIn person k \<longrightarrow> k = god"
    "\<forall> k. happyIn person k \<longrightarrow> sees person k"
  shows "sees person god"
  using assms by auto

lemma the_fathers_comprehensive_knowledge_of_the_son_sets_a_stronger_standard_than_created_vision:
  fixes blessed :: "'person"
    and sees matchesDivineKnowledge :: "'person \<Rightarrow> bool"
  assumes "sees blessed"
    "\<not> matchesDivineKnowledge blessed"
  shows "\<not> (\<forall> p. sees p \<longrightarrow> matchesDivineKnowledge p)"
  using assms by auto

lemma the_material_and_formal_senses_of_infinite_allow_opposite_epistemic_consequences:
  fixes matter god :: "'kind"
    and infinite intelligible :: "'kind \<Rightarrow> bool"
  assumes "infinite matter \<and> \<not> intelligible matter"
    "infinite god \<and> intelligible god"
  shows "(\<exists> k. infinite k \<and> \<not> intelligible k) \<and> \<not> (\<forall> k. infinite k \<longrightarrow> \<not> intelligible k)"
  using assms by auto

lemma surpassing_all_received_beings_is_consistent_with_self_subsistence:
  fixes god :: "'kind"
    and subsists received real :: "'kind \<Rightarrow> bool"
  assumes "subsists god"
    "\<forall> k. subsists k \<longrightarrow> real k"
    "\<forall> k. subsists k \<longrightarrow> \<not> received k"
  shows "real god \<and> \<not> received god"
  using assms by auto

lemma an_effect_can_be_related_to_its_cause_without_a_finite_quantitative_ratio:
  fixes effect :: "'kind"
    and depends related ratio :: "'kind \<Rightarrow> bool"
  assumes "depends effect"
    "\<forall> k. depends k \<longrightarrow> related k"
    "\<not> ratio effect"
  shows "related effect \<and> \<not> (\<forall> k. related k \<longrightarrow> ratio k)"
  using assms by auto

lemma being_likened_and_seeing_coincide_in_john_without_yet_identifying_the_likeness_as_a_representative_medium:
  fixes blessed :: "'person"
    and likeGod sees representedMedium :: "'person \<Rightarrow> bool"
  assumes "likeGod blessed \<and> sees blessed"
    "\<forall> p. likeGod p \<longrightarrow> sees p \<longrightarrow> representedMedium p"
  shows "representedMedium blessed"
  using assms by auto

lemma extending_augustines_likeness_in_knowledge_to_every_mode_would_include_beatific_vision:
  fixes blessed :: "'person"
    and sees knows likeness :: "'person \<Rightarrow> bool"
  assumes "sees blessed"
    "\<forall> p. sees p \<longrightarrow> knows p"
    "\<forall> p. knows p \<longrightarrow> likeness p"
  shows "likeness blessed"
  using assms by auto

lemma the_analogy_with_sensation_requires_every_actualizing_form_to_be_a_created_representation:
  fixes subject :: "'person"
    and sees actualizedByForm createdMedium :: "'person \<Rightarrow> bool"
  assumes "sees subject"
    "\<forall> p. sees p \<longrightarrow> actualizedByForm p"
    "\<forall> p. actualizedByForm p \<longrightarrow> createdMedium p"
  shows "createdMedium subject"
  using assms by auto

lemma pauls_opposition_of_mirror_and_face_to_face_excludes_a_representing_likeness_on_augustines_reading:
  fixes act :: "'kind"
    and essential mirror createdRepresentation :: "'kind \<Rightarrow> bool"
  assumes "essential act"
    "\<forall> k. essential k \<longrightarrow> \<not> mirror k"
    "\<forall> k. createdRepresentation k \<longrightarrow> mirror k"
  shows "\<not> createdRepresentation act"
  using assms by auto

lemma a_light_strengthening_the_knower_and_a_species_representing_the_object_have_distinct_offices:
  fixes light :: "'kind"
    and strengthens represents :: "'kind \<Rightarrow> bool"
  assumes "strengthens light"
    "\<not> represents light"
  shows "(\<exists> k. strengthens k) \<and> \<not> (\<forall> k. strengthens k \<longrightarrow> represents k)"
  using assms by auto

lemma the_lower_created_species_fails_three_tests_for_representing_the_divine_essence:
  fixes image :: "'kind"
    and representative adequateOrder ownBeing unlimited :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. representative k \<longrightarrow> adequateOrder k \<and> ownBeing k \<and> unlimited k"
    "\<not> adequateOrder image \<and> \<not> ownBeing image \<and> \<not> unlimited image"
  shows "(representative image \<longrightarrow> False) \<and> \<not> (adequateOrder image \<or> ownBeing image \<or> unlimited image)"
  using assms by auto

lemma the_likeness_promised_in_john_can_consist_in_a_gift_empowering_vision:
  fixes blessed :: "'person"
    and likeGod receivesLight equipped :: "'person \<Rightarrow> bool"
  assumes "likeGod blessed"
    "\<forall> p. likeGod p \<longrightarrow> receivesLight p"
    "\<forall> p. receivesLight p \<longrightarrow> equipped p"
  shows "receivesLight blessed \<and> equipped blessed"
  using assms by auto

lemma a_likeness_required_in_pilgrimage_need_not_be_the_object_medium_in_glory:
  fixes way glory :: "'kind"
    and hasImage :: "'kind \<Rightarrow> bool"
  assumes "hasImage way"
    "\<not> hasImage glory"
  shows "way \<noteq> glory \<and> \<not> (\<forall> k. hasImage k)"
  using assms by auto

lemma the_divine_essence_can_actualize_the_intellect_without_being_a_created_form:
  fixes essence :: "'kind"
    and actualizes created :: "'kind \<Rightarrow> bool"
  assumes "actualizes essence"
    "\<not> created essence"
  shows "\<not> (\<forall> k. actualizes k \<longrightarrow> created k)"
  using assms by auto

end
