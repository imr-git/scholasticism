theory Aquinas_SupplementSeeingGodInCreatedThings
  imports Aquinas_SupplementPossibleAndImmediateVision
begin

lemma jobs_use_of_eye_supports_an_argument_from_a_lesser_to_a_greater_power_only_on_a_bodily_reading:
  fixes job glorified :: "'kind"
    and seesByEye :: "'kind \<Rightarrow> bool"
    and power :: "'kind \<Rightarrow> nat"
  assumes "seesByEye job"
    "power job < power glorified"
    "\<forall> x y. power x < power y \<longrightarrow> seesByEye x \<longrightarrow> seesByEye y"
  shows "seesByEye glorified"
  using assms(1,2) assms(3)[rule_format, where x=job and y=glorified] by blast

lemma jobs_in_my_flesh_entails_vision_by_flesh_only_if_embodiment_identifies_the_instrument:
  fixes job :: "'person"
    and embodied sees usesEyes :: "'person \<Rightarrow> bool"
  assumes "embodied job \<and> sees job"
    "\<forall> p. embodied p \<longrightarrow> sees p \<longrightarrow> usesEyes p"
  shows "usesEyes job"
  using assms by auto

lemma augustines_proposal_about_incorporeal_objects_reaches_divine_vision_only_under_an_additional_rule_of_elevation:
  fixes eye :: "'kind"
    and seesImmaterial elevable :: "'kind \<Rightarrow> bool"
  assumes "seesImmaterial eye"
    "\<forall> k. seesImmaterial k \<longrightarrow> elevable k"
  shows "elevable eye"
  using assms by auto

lemma symmetry_of_difference_does_not_itself_supply_symmetry_of_cognitive_access:
  fixes spirit body :: "'kind"
    and accesses :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "accesses spirit body"
    "\<forall> x y. accesses x y \<longrightarrow> accesses y x"
  shows "accesses body spirit"
  using assms by auto

lemma the_inversion_from_carnal_mind_to_spiritual_flesh_depends_on_transferring_an_operative_mode:
  fixes carnalMind spiritualFlesh needsImages seesSpirits :: "bool"
  assumes "carnalMind"
    "carnalMind \<longrightarrow> needsImages"
    "spiritualFlesh"
    "needsImages \<longrightarrow> spiritualFlesh \<longrightarrow> seesSpirits"
  shows "seesSpirits"
  using assms by auto

lemma a_body_sharing_in_beatitude_needs_an_independent_act_of_vision_only_if_every_recipient_performs_the_beatifying_act:
  fixes body soul :: "'kind"
    and blessed sees :: "'kind \<Rightarrow> bool"
  assumes "blessed body \<and> blessed soul"
    "\<forall> k. blessed k \<longrightarrow> sees k"
  shows "sees body \<and> sees soul"
  using assms by auto

lemma ontological_presence_is_sufficient_for_sensory_apprehension_only_under_a_single_rule_for_all_powers:
  fixes intellect eye :: "'kind"
    and present apprehends :: "'kind \<Rightarrow> bool"
  assumes "present intellect \<and> present eye"
    "\<forall> k. present k \<longrightarrow> apprehends k"
  shows "apprehends intellect \<and> apprehends eye"
  using assms by auto

lemma ambroses_exclusion_of_bodily_apprehension_reaches_each_bodily_sense_under_the_common_organ_condition:
  fixes god :: "'kind"
    and organ :: "'kind \<Rightarrow> bool"
    and perceives :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and bounded :: "'kind \<Rightarrow> bool"
  assumes "\<not> bounded god"
    "\<forall> k x. organ k \<longrightarrow> perceives k x \<longrightarrow> bounded x"
  shows "\<forall> k. organ k \<longrightarrow> \<not> perceives k god"
  using assms by auto

lemma the_three_named_persons_are_all_included_in_jeromes_contrast_between_flesh_and_mind:
  fixes father son spirit :: "'kind"
    and divine seenAsDivineByFlesh :: "'kind \<Rightarrow> bool"
  assumes "divine father \<and> divine son \<and> divine spirit"
    "\<forall> k. divine k \<longrightarrow> \<not> seenAsDivineByFlesh k"
  shows "\<not> seenAsDivineByFlesh father \<and> \<not> seenAsDivineByFlesh son \<and> \<not> seenAsDivineByFlesh spirit"
  using assms by auto

lemma jeromes_organ_argument_is_an_instance_of_the_earlier_demonstration_of_the_range_of_bodily_sense:
  fixes god :: "'person"
    and eye :: "'kind"
    and sensory usesOrgan :: "'kind \<Rightarrow> bool"
    and perceives :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and corporeal :: "'person \<Rightarrow> bool"
  assumes "\<forall> k. sensory k \<longrightarrow> usesOrgan k"
    "\<forall> k p. usesOrgan k \<longrightarrow> perceives k p \<longrightarrow> corporeal p"
    "\<not> corporeal god"
    "sensory eye"
  shows "\<not> perceives eye god"
  using bodily_sense_cannot_see_incorporeal_essence[where god=god and sensory=sensory and usesOrgan=usesOrgan and perceives=perceives and corporeal=corporeal, OF assms(1,2,3)] assms(4) by blast

lemma the_promised_angelic_life_inherits_augustines_restriction_on_the_bodily_mode_of_seeing:
  fixes resurrected angelic :: "'kind"
    and seesAsBodiesAreSeen :: "'kind \<Rightarrow> bool"
  assumes "resurrected = angelic"
    "\<not> seesAsBodiesAreSeen angelic"
  shows "\<not> seesAsBodiesAreSeen resurrected"
  using assms by auto

lemma locating_the_image_in_mind_excludes_flesh_as_the_power_of_essential_vision_on_the_images_criterion:
  fixes flesh mind :: "'kind"
    and image capable :: "'kind \<Rightarrow> bool"
  assumes "image mind \<and> \<not> image flesh"
    "\<forall> k. capable k \<longrightarrow> image k"
  shows "image mind \<and> \<not> capable flesh"
  using assms by auto

lemma the_proper_and_common_objects_of_unchanged_bodily_sight_jointly_exclude_the_essence_as_per_se_visible:
  fixes god :: "'kind"
    and perSe colour magnitude :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. perSe k \<longrightarrow> colour k \<or> magnitude k"
    "\<not> colour god \<and> \<not> magnitude god"
  shows "\<not> perSe god"
  using assms by auto

lemma immediate_recognition_accompanying_a_visible_sign_differs_from_inference_to_a_hidden_cause:
  fixes speech glory :: "'kind"
    and visible recognized inferred :: "'kind \<Rightarrow> bool"
  assumes "visible speech \<and> visible glory"
    "\<forall> k. visible k \<longrightarrow> recognized k \<and> \<not> inferred k"
  shows "(recognized speech \<and> \<not> inferred speech) \<and> (recognized glory \<and> \<not> inferred glory)"
  using assms by auto

lemma the_eye_of_the_heart_reading_of_job_does_not_establish_bodily_vision:
  fixes inJob heart body :: "'kind"
  assumes "inJob = heart"
    "heart \<noteq> body"
  shows "inJob \<noteq> body"
  using assms by auto

lemma being_in_the_flesh_while_seeing_does_not_determine_the_bodily_eye_as_the_instrument:
  fixes job :: "'person"
    and embodied sees byEye :: "'person \<Rightarrow> bool"
  assumes "embodied job \<and> sees job"
    "\<not> byEye job"
  shows "\<not> (\<forall> p. embodied p \<longrightarrow> sees p \<longrightarrow> byEye p)"
  using assms by auto

lemma a_conditional_about_a_superior_power_does_not_affirm_its_sensory_antecedent:
  shows "\<exists>(byEye::bool)(strong::bool). (byEye \<longrightarrow> strong) \<and> \<not> byEye"
  by (rule exI[where x=False], simp)

lemma intellectual_access_to_bodies_does_not_reverse_the_dependency_on_a_material_organ:
  fixes mind body :: "'kind"
    and knows :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knows mind body"
    "\<not> knows body mind"
  shows "\<not> (\<forall> x y. knows x y \<longrightarrow> knows y x)"
  using assms by blast

lemma a_sensory_origin_for_a_concept_leaves_its_intellectual_mode_distinct_from_corporeal_reception:
  fixes thought essence :: "'kind"
    and fromSense bodilyMode seenByEye :: "'kind \<Rightarrow> bool"
  assumes "fromSense thought \<and> \<not> bodilyMode thought"
    "\<not> bodilyMode essence"
    "\<forall> k. seenByEye k \<longrightarrow> bodilyMode k"
  shows "\<not> (\<forall> k. fromSense k \<longrightarrow> bodilyMode k) \<and> \<not> seenByEye essence"
  using assms by auto

lemma the_bodys_participation_in_beatitude_can_follow_the_act_of_a_distinct_power:
  fixes soul body :: "'kind"
    and seesEssence receivesGlory seesSigns :: "'kind \<Rightarrow> bool"
  assumes "seesEssence soul"
    "seesEssence soul \<longrightarrow> receivesGlory body"
    "seesSigns body \<and> \<not> seesEssence body"
  shows "(receivesGlory body \<and> seesSigns body) \<and> \<not> seesEssence body"
  using assms by auto

lemma presence_of_the_same_object_to_two_powers_can_yield_different_acts_because_their_aptitudes_differ:
  fixes mind eye :: "'kind"
    and presence spiritual knows :: "'kind \<Rightarrow> bool"
  assumes "presence mind \<and> presence eye"
    "spiritual mind \<and> \<not> spiritual eye"
    "\<forall> k. presence k \<longrightarrow> spiritual k \<longrightarrow> knows k"
    "\<forall> k. knows k \<longrightarrow> spiritual k"
  shows "knows mind \<and> \<not> knows eye"
  using assms by auto

end
