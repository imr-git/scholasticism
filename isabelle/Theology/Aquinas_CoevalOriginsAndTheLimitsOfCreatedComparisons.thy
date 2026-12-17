theory Aquinas_CoevalOriginsAndTheLimitsOfCreatedComparisons
  imports Aquinas_EqualPerfectionWithoutBodilyMeasure
begin

datatype comparison_42 = PointToLineWitness42 | SunRayWitness42 | SealImpressionWitness42 | ImplantedWillWitness42 | InherentAccidentWitness42 | AbstractedFormWitness42 | AwakenedWillWitness42 | MaterialStatueWitness42 | ProducedMotionWitness42 | SpeciesFromGenusWitness42 | ChestFromPlanWitness42 | HumanBirthWitness42 | RadianceWitness42 | EmissionWitness42 | ImageWitness42 | ProgressionWitness42 | OverflowWitness42 | MotionWitness42 | ActionWitness42 | WillWitness42 | TypePatternWitness42

definition comparisonsInTheSumma42 :: "comparison_42 list" where
  "comparisonsInTheSumma42 = [PointToLineWitness42, SunRayWitness42, SealImpressionWitness42, ImplantedWillWitness42, InherentAccidentWitness42, AbstractedFormWitness42, AwakenedWillWitness42, MaterialStatueWitness42, ProducedMotionWitness42, SpeciesFromGenusWitness42, ChestFromPlanWitness42, HumanBirthWitness42]"

definition comparisonsInCandidus42 :: "comparison_42 list" where
  "comparisonsInCandidus42 = [RadianceWitness42, SunRayWitness42, PointToLineWitness42, EmissionWitness42, ImageWitness42, SealImpressionWitness42, ProgressionWitness42, OverflowWitness42, MotionWitness42, ActionWitness42, WillWitness42, TypePatternWitness42]"

lemma the_two_twelve_member_lists_share_some_comparisons_but_not_the_order_or_the_closing_example_of_human_birth:
  shows "length comparisonsInTheSumma42 = 12 \<and> length comparisonsInCandidus42 = 12 \<and> comparisonsInTheSumma42 \<noteq> comparisonsInCandidus42 \<and> HumanBirthWitness42 \<in> set comparisonsInTheSumma42 \<and> \<not> (HumanBirthWitness42 \<in> set comparisonsInCandidus42)"
  by (simp add: comparisonsInTheSumma42_def comparisonsInCandidus42_def)

lemma the_created_analogies_exhibit_failures_of_simplicity_nature_subsistence_and_consubstantial_production:
  fixes point ray stamp planted accident formImage :: "'kind"
    and lacksSimplicity otherNature otherSubstance lacksPower lacksSubsistence complete :: "'kind \<Rightarrow> bool"
  assumes "lacksSimplicity point \<and> otherNature ray"
    "(otherSubstance stamp \<and> lacksPower stamp) \<and> otherSubstance planted"
    "lacksSubsistence accident \<and> lacksSimplicity formImage"
    "\<forall> k. lacksSimplicity k \<or> otherNature k \<or> otherSubstance k \<or> lacksPower k \<or> lacksSubsistence k \<longrightarrow> \<not> complete k"
  shows "(\<not> complete point \<and> \<not> complete ray \<and> \<not> complete stamp) \<and> \<not> complete planted \<and> \<not> complete accident \<and> \<not> complete formImage"
  using assms by blast

lemma a_time_of_awakening_or_birth_material_shaping_a_moved_effect_and_generic_predication_limit_the_remaining_comparisons:
  fixes awakened statue motionCase genusCase birth :: "'kind"
    and delayed material madeEffect generic complete :: "'kind \<Rightarrow> bool"
  assumes "delayed awakened \<and> material statue \<and> madeEffect motionCase \<and> generic genusCase \<and> delayed birth"
    "\<forall> k. delayed k \<or> material k \<or> madeEffect k \<or> generic k \<longrightarrow> \<not> complete k"
  shows "(\<not> complete awakened \<and> \<not> complete statue \<and> \<not> complete motionCase) \<and> \<not> complete genusCase \<and> \<not> complete birth"
  using assms by blast

lemma deriving_inequality_in_one_of_two_respects_requires_covering_every_origin_by_the_defective_examples:
  fixes divineOrigin :: "'kind"
    and classified unequalNature unequalDuration :: "'kind \<Rightarrow> bool"
  assumes "classified divineOrigin"
    "\<forall> k. classified k \<longrightarrow> unequalNature k \<or> unequalDuration k"
  shows "\<not> (\<not> unequalNature divineOrigin \<and> \<not> unequalDuration divineOrigin)"
  using assms by blast

lemma calling_every_origin_a_beginning_in_duration_would_exclude_an_eternal_son_and_spirit:
  fixes son spirit :: "'person"
    and fromAnother begins eternal :: "'person \<Rightarrow> bool"
  assumes "fromAnother son \<and> fromAnother spirit"
    "\<forall> p. fromAnother p \<longrightarrow> begins p"
    "\<forall> p. eternal p \<longrightarrow> \<not> begins p"
  shows "\<not> eternal son \<and> \<not> eternal spirit"
  using assms by blast

lemma the_proposed_symmetry_between_corruption_and_generation_would_require_a_prior_absence_of_the_generated_son:
  fixes son :: "'person"
    and born :: "'person \<Rightarrow> bool"
    and existsAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "born son"
    "\<forall> p. born p \<longrightarrow> (\<exists> t. \<not> existsAt p t)"
  shows "(\<exists> t. \<not> existsAt son t) \<and> \<not> (\<forall> t. existsAt son t)"
  using assms by blast

lemma distinctively_temporal_readings_of_always_being_born_and_born_at_one_instant_each_imply_a_deficiency:
  fixes existsSon finished :: "'kind \<Rightarrow> bool"
    and ongoing dated :: "bool"
  assumes "ongoing \<or> dated"
    "ongoing \<longrightarrow> (\<forall> t. \<not> finished t)"
    "dated \<longrightarrow> (\<exists> t. \<not> existsSon t)"
  shows "\<not> ((\<exists> t. finished t) \<and> (\<forall> t. existsSon t))"
  using assms by blast

lemma mutual_coeternity_precludes_a_date_at_which_one_person_existed_in_the_absence_of_another:
  fixes father son spirit :: "'person"
    and existsAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t. existsAt father t \<longleftrightarrow> existsAt son t"
    "\<forall> t. existsAt son t \<longleftrightarrow> existsAt spirit t"
  shows "\<not> (\<exists> t. existsAt father t \<and> \<not> existsAt son t) \<and> \<not> (\<exists> t. existsAt son t \<and> \<not> existsAt spirit t)"
  using assms by blast

lemma choice_of_time_immature_power_and_a_successive_action_exhaust_the_proposed_explanations_of_delay:
  fixes fatherExists sonExists choosesLater immature successive :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. fatherExists t \<longrightarrow> \<not> sonExists t \<longrightarrow> choosesLater t \<or> immature t \<or> successive t"
    "\<forall> t. \<not> choosesLater t"
    "\<forall> t. \<not> immature t"
    "\<forall> t. \<not> successive t"
  shows "(\<forall> t. fatherExists t \<longrightarrow> sonExists t) \<and> \<not> (\<exists> t. fatherExists t \<and> \<not> sonExists t)"
  using assms by blast

lemma radiance_word_and_son_evidence_different_perfections_and_their_evidence_can_be_combined:
  fixes brightness word son coeternity impassibility consubstantiality :: "'kind"
    and warrants :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "warrants brightness coeternity \<and> warrants word impassibility \<and> warrants son consubstantiality"
    "\<not> warrants son coeternity"
  shows "((\<exists> a. warrants a coeternity) \<and> (\<exists> a. warrants a impassibility) \<and> (\<exists> a. warrants a consubstantiality)) \<and> \<not> (\<forall> p. warrants son p)"
  using assms by blast

lemma an_intellectual_word_need_not_lag_behind_an_intellect_that_never_passes_from_potentiality_to_act:
  fixes divineIntellect humanLearner :: "'kind"
    and delayedWord passesToAct :: "'kind \<Rightarrow> bool"
  assumes "\<forall> i. delayedWord i \<longrightarrow> passesToAct i"
    "\<not> passesToAct divineIntellect"
    "delayedWord humanLearner"
  shows "\<not> delayedWord divineIntellect \<and> passesToAct humanLearner \<and> humanLearner \<noteq> divineIntellect"
  using assms by metis

lemma a_begotten_eternal_son_can_have_a_personal_principle_without_a_beginning_in_duration:
  fixes father son :: "'person"
    and everlasting born unbegotten :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromPerson son father"
    "everlasting son"
    "born son"
    "unbegotten father"
    "\<forall> p. unbegotten p \<longrightarrow> \<not> born p"
  shows "(fromPerson son father \<and> father \<noteq> son) \<and> \<not> (\<forall> p. everlasting p \<longrightarrow> unbegotten p)"
  using a_principle_from_a_principle_can_be_coeternal_with_the_unbegotten_source[where father=father and son=son and everlasting=everlasting and born=born and unbegotten=unbegotten and fromPerson=fromPerson] assms by blast

lemma a_real_change_in_corruption_does_not_make_every_birth_a_change:
  fixes son :: "'person"
    and born corrupts changes :: "'person \<Rightarrow> bool"
  assumes "born son"
    "\<not> changes son"
    "\<forall> p. corrupts p \<longrightarrow> changes p"
  shows "\<not> corrupts son \<and> \<not> (\<forall> p. born p \<longrightarrow> changes p)"
  using assms by blast

lemma the_permanence_of_eternal_sonship_and_the_completeness_of_birth_exclude_both_lateness_and_incompletion:
  fixes isSon born :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. isSon t"
    "\<forall> t. isSon t \<longrightarrow> born t"
  shows "(\<forall> t. born t) \<and> \<not> (\<exists> t. \<not> born t) \<and> \<not> (\<exists> t. \<not> isSon t)"
  using eternal_generation_excludes_an_unfinished_birth[where isSon=isSon and born=born] assms by blast

end
