theory Aquinas_TheOldMansEyeAndTheSeparatedSoulsModeOfUnderstanding
  imports Aquinas_TheFirstCauseOfKnowingAndTheFirstThingKnown
begin

lemma the_variation_of_sight_with_the_condition_of_the_eye_can_locate_the_loss_in_its_instrument:
  fixes impaired restored :: "'state"
    and eyeSound subjectRemains sees :: "'state \<Rightarrow> bool"
  assumes "subjectRemains impaired \<and> subjectRemains restored"
    "\<forall> s. subjectRemains s \<longrightarrow> (sees s \<longleftrightarrow> eyeSound s)"
    "\<not> eyeSound impaired \<and> eyeSound restored"
  shows "(\<not> sees impaired \<and> sees restored) \<and> (subjectRemains impaired \<and> subjectRemains restored) \<and> impaired \<noteq> restored"
  using assms by blast

lemma a_sensory_requirement_for_embodied_thought_extends_to_the_separate_state_only_if_the_requirement_is_state_independent:
  fixes disturbed apart :: "'state"
    and needsImage hasImage thinks :: "'state \<Rightarrow> bool"
  assumes "needsImage disturbed \<and> \<not> hasImage disturbed"
    "\<forall> s. needsImage s \<longrightarrow> thinks s \<longrightarrow> hasImage s"
    "thinks apart \<and> \<not> hasImage apart"
  shows "\<not> thinks disturbed \<and> \<not> needsImage apart \<and> \<not> (\<forall> s. thinks s \<longrightarrow> hasImage s)"
  using assms by blast

lemma the_objections_four_proposed_sources_of_intelligible_species_require_a_distinct_exclusion_in_the_case_of_a_child:
  fixes innate newlyAbstracted stored infused understands grace naturalKnowledge :: "bool"
  assumes "understands \<longrightarrow> innate \<or> newlyAbstracted \<or> stored \<or> infused"
    "\<not> innate \<and> \<not> newlyAbstracted \<and> \<not> stored"
    "grace \<longrightarrow> \<not> naturalKnowledge"
  shows "(understands \<longrightarrow> infused) \<and> ((infused \<longrightarrow> grace) \<longrightarrow> naturalKnowledge \<longrightarrow> \<not> understands)"
  using assms by blast

lemma aristotles_separability_test_yields_an_operation_proper_to_the_soul_given_actual_separability:
  fixes thought :: "'act"
    and proper :: "'act \<Rightarrow> bool"
    and separable :: "bool"
  assumes "(\<not> (\<exists> a. proper a)) \<longrightarrow> \<not> separable"
    "separable"
    "\<forall> a. proper a \<longrightarrow> a = thought"
  shows "proper thought \<and> (\<exists> a. proper a)"
  using assms by blast

lemma treating_the_body_only_as_a_hindrance_to_the_soul_would_leave_the_good_of_the_body_as_the_only_benefit_of_union:
  fixes union alone :: "'course"
    and bodilyGood soulGood :: "'course \<Rightarrow> nat"
  assumes "bodilyGood alone < bodilyGood union"
    "soulGood union < soulGood alone"
    "(bodilyGood alone < bodilyGood union \<longrightarrow> soulGood alone \<le> soulGood union)"
  shows "False"
  using assms by simp

lemma an_unchanged_nature_can_support_two_operating_modes_when_union_changes_the_subjects_mode_of_being:
  fixes joined apart :: "'state"
    and essence :: "'state \<Rightarrow> 'nature"
    and beingMode actionMode :: "'state \<Rightarrow> 'mode"
    and follows :: "'mode \<Rightarrow> 'mode"
  assumes "essence joined = essence apart"
    "\<forall> s. actionMode s = follows (beingMode s)"
    "follows (beingMode joined) \<noteq> follows (beingMode apart)"
  shows "(essence joined = essence apart \<and> actionMode joined \<noteq> actionMode apart) \<and> \<not> (\<forall> s t. essence s = essence t \<longrightarrow> actionMode s = actionMode t)"
  using assms by metis

lemma the_more_universal_representation_can_be_less_instructive_for_a_learner_who_cannot_distinguish_its_instances:
  fixes first second :: "'object"
    and general particular :: "'object \<Rightarrow> 'sign"
  assumes "first \<noteq> second"
    "general first = general second"
    "particular first \<noteq> particular second"
  shows "(\<not> (\<exists> f. \<forall> x. f (general x) = x)) \<and> particular first \<noteq> particular second"
  using assms by metis

lemma the_absolute_rank_of_two_ways_of_understanding_does_not_determine_their_relative_benefit_for_the_lowest_intellect:
  fixes sensory apart :: "'route"
    and dignity humanPrecision :: "'route \<Rightarrow> nat"
  assumes "dignity sensory < dignity apart"
    "humanPrecision apart < humanPrecision sensory"
  shows "sensory \<noteq> apart \<and> \<not> (\<forall> x y. dignity x < dignity y \<longrightarrow> humanPrecision x \<le> humanPrecision y)"
  using assms by (metis less_irrefl not_less)

lemma the_capacity_for_understanding_without_a_bodily_organ_preserves_the_reason_for_natural_union:
  fixes apart joined :: "'state"
    and separated receives understands usesOrgan :: "'state \<Rightarrow> bool"
    and precision :: "'state \<Rightarrow> nat"
  assumes "separated apart"
    "\<forall> x. separated x \<longrightarrow> receives x"
    "\<forall> x. receives x \<longrightarrow> understands x"
    "\<forall> x. separated x \<longrightarrow> \<not> usesOrgan x"
    "precision apart < precision joined"
  shows "(understands apart \<and> \<not> usesOrgan apart) \<and> precision apart < precision joined \<and> \<not> (\<forall> x. understands x \<longrightarrow> usesOrgan x)"
  proof -
  have separateCase: "understands apart \<and> \<not> usesOrgan apart" using separation_allows_understanding_without_the_bodily_image[where soul=apart and separated=separated and receivesIntelligibles=receives and understands=understands and usesOrgan=usesOrgan, OF assms(1-4)] .
  show ?thesis using separateCase assms(5) by blast
qed

lemma loss_of_the_composites_operation_is_compatible_with_an_intellectual_operation_of_the_separated_subject:
  fixes embodied separate :: "'operation"
    and needsOrgan possible :: "'operation \<Rightarrow> bool"
  assumes "\<forall> t. needsOrgan t \<longrightarrow> \<not> possible t"
    "needsOrgan embodied"
    "possible separate"
  shows "(\<not> possible embodied \<and> \<not> needsOrgan separate) \<and> \<not> (\<forall> t. \<not> possible t)"
  using assms by blast

lemma the_application_to_disturbed_imagination_has_the_same_restricted_scope_as_the_alternative_reply_about_images:
  fixes disturbed apart :: "'state"
    and needsImage hasImage thinks :: "'state \<Rightarrow> bool"
  assumes "needsImage disturbed \<and> \<not> hasImage disturbed"
    "\<forall> s. needsImage s \<longrightarrow> thinks s \<longrightarrow> hasImage s"
    "thinks apart \<and> \<not> hasImage apart"
  shows "(\<not> thinks disturbed \<and> thinks apart) \<and> \<not> (\<forall> s. thinks s \<longrightarrow> hasImage s)"
  using a_sensory_requirement_for_embodied_thought_extends_to_the_separate_state_only_if_the_requirement_is_state_independent[where disturbed=disturbed and apart=apart and needsImage=needsImage and hasImage=hasImage and thinks=thinks, OF assms] assms(3) by blast

lemma divine_authorship_of_natural_light_and_of_grace_does_not_identify_every_received_species_as_an_effect_of_special_grace:
  fixes received :: "'form"
    and fromGod naturallyGiven specialGrace retained :: "'form \<Rightarrow> bool"
  assumes "fromGod received \<and> naturallyGiven received"
    "\<forall> f. naturallyGiven f \<longrightarrow> \<not> specialGrace f"
    "\<not> retained received"
  shows "(fromGod received \<and> \<not> specialGrace received) \<and> \<not> retained received \<and> \<not> (\<forall> f. fromGod f \<longrightarrow> specialGrace f)"
  using assms by blast

end
