theory Aquinas_SupplementAffinityAndPublicHonesty
  imports Aquinas_SupplementAffinityAndHistoricalCauses
begin

lemma the_objection_from_dishonor_requires_every_effect_to_share_the_moral_character_of_its_source:
  fixes union tie :: "'e"
    and honorable :: "'e \<Rightarrow> bool"
    and produces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> honorable union"
      "honorable tie"
      "(\<forall> x y. produces x y \<longrightarrow> honorable y \<longrightarrow> honorable x)"
  shows "\<not> produces union tie"
  using assms by blast

lemma the_kinship_objection_requires_the_same_pair_to_be_unable_to_bear_different_relations_on_different_grounds:
  fixes first second :: "'e"
    and bloodKin affinity :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "bloodKin first second"
      "(\<forall> x y. bloodKin x y \<longrightarrow> \<not> affinity x y)"
  shows "\<not> affinity first second"
  using assms by blast

lemma a_common_moral_class_transfers_the_absence_of_affinity_only_if_that_class_is_the_causal_differentia:
  fixes one other :: "'e"
    and illicit groundsAffinity :: "'e \<Rightarrow> bool"
  assumes "illicit one \<and> illicit other"
      "\<not> groundsAffinity one"
      "(\<forall> x y. illicit x \<longrightarrow> illicit y \<longrightarrow> groundsAffinity y \<longrightarrow> groundsAffinity x)"
  shows "\<not> groundsAffinity other"
  using assms by blast

lemma pauls_one_body_description_supplies_the_ground_of_affinity_if_what_matters_is_the_union_itself:
  fixes act :: "'e"
    and oneBody groundsAffinity :: "'e \<Rightarrow> bool"
  assumes "oneBody act"
      "(\<forall> x. oneBody x \<longrightarrow> groundsAffinity x)"
  shows "groundsAffinity act"
  using assms by blast

lemma the_definition_admits_a_witness_having_the_required_bodily_ground_outside_the_marital_setting:
  fixes act :: "'e"
    and bodilyGround marital givesAffinity :: "'e \<Rightarrow> bool"
  assumes "bodilyGround act \<and> \<not> marital act"
      "(\<forall> x. bodilyGround x \<longrightarrow> givesAffinity x)"
  shows "(\<exists> x. givesAffinity x \<and> \<not> marital x)"
  using assms by blast

lemma a_single_act_can_have_a_natural_feature_grounding_affinity_and_an_additional_feature_carrying_the_moral_disorder:
  fixes act :: "'e"
    and naturalGround disorder groundsAffinity :: "'e \<Rightarrow> bool"
  assumes "naturalGround act \<and> disorder act"
      "(\<forall> x. naturalGround x \<longrightarrow> groundsAffinity x)"
  shows "groundsAffinity act \<and> disorder act"
  using assms by blast

definition affine_through_relative :: "('p \<Rightarrow> 'p \<Rightarrow> bool) \<Rightarrow> ('p \<Rightarrow> 'p \<Rightarrow> bool) \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
 "affine_through_relative kin unions x y \<longleftrightarrow> x \<noteq> y \<and> (\<exists>middle. kin x middle \<and> unions middle y)"
lemma distinct_paternal_and_maternal_paths_allow_overlap_of_kinship_and_affinity_without_reflexive_affinity:
  assumes "kin subject paternalRelative" "kin subject maternalRelative" "unions paternalRelative maternalRelative"
      "subject \<noteq> maternalRelative"
  shows "kin subject maternalRelative \<and> affine_through_relative kin unions subject maternalRelative \<and>
      \<not> affine_through_relative kin unions subject subject"
  using assms unfolding affine_through_relative_def by blast

lemma the_absence_of_the_generative_ground_distinguishes_the_case_raised_by_the_third_objection:
  fixes act :: "'e"
    and meetsGenerativeCriterion groundsBodilyAffinity :: "'e \<Rightarrow> bool"
  assumes "\<not> meetsGenerativeCriterion act"
      "(\<forall> x. groundsBodilyAffinity x \<longrightarrow> meetsGenerativeCriterion x)"
  shows "\<not> groundsBodilyAffinity act"
  using assms by blast

lemma an_ending_betrothal_would_remove_every_derived_tie_only_if_the_ground_had_to_remain_active:
  fixes later :: "'e"
    and betrothed related :: "'e \<Rightarrow> bool"
  assumes "\<not> betrothed later"
      "(\<forall> t. related t \<longrightarrow> betrothed t)"
  shows "\<not> related later"
  using assms by blast

lemma failure_of_the_physically_nearer_case_defeats_betrothal_only_if_the_effect_is_monotone_in_physical_proximity:
  fixes promise incompleteAct :: "'e"
    and bodilyProximity :: "'e \<Rightarrow> nat"
    and producesTie :: "'e \<Rightarrow> bool"
  assumes "bodilyProximity promise < bodilyProximity incompleteAct"
      "\<not> producesTie incompleteAct"
      "(\<forall> x y. bodilyProximity x < bodilyProximity y \<longrightarrow> producesTie x \<longrightarrow> producesTie y)"
  shows "\<not> producesTie promise"
  using assms by blast

lemma a_promise_by_ineligible_parties_can_defeat_unqualified_sufficiency_of_every_promise_for_the_instituted_tie:
  fixes defective :: "'e"
    and promise createsTie :: "'e \<Rightarrow> bool"
  assumes "promise defective \<and> \<not> createsTie defective"
  shows "\<not> ((\<forall> x. promise x \<longrightarrow> createsTie x))"
  using assms by blast

lemma the_decretal_case_of_a_brothers_former_betrothed_demonstrates_a_prohibition_even_without_resolving_its_precise_kind:
  fixes woman :: "'e"
    and betrothedToBrother canMarry :: "'e \<Rightarrow> bool"
  assumes "betrothedToBrother woman \<and> \<not> canMarry woman"
  shows "(\<exists> x. betrothedToBrother x \<and> \<not> canMarry x)"
  using assms by blast

lemma a_past_valid_promise_can_remain_a_ground_of_the_instituted_tie_after_the_betrothal_itself_has_ended:
  fixes later :: "'e"
    and earlierValidPromise stillBetrothed publicHonesty :: "'e \<Rightarrow> bool"
  assumes "earlierValidPromise later \<and> \<not> stillBetrothed later"
      "(\<forall> t. earlierValidPromise t \<longrightarrow> publicHonesty t)"
  shows "publicHonesty later \<and> \<not> stillBetrothed later"
  using assms by blast

datatype source_of_marital_connection =
  QualifyingBodilyUnion | PresentMarriageAgreement | ValidBetrothal | NoCompletedGround
datatype derived_marital_tie = AffinityTie | PublicHonestyTie
fun derived_tie_from :: "source_of_marital_connection \<Rightarrow> derived_marital_tie option" where
 "derived_tie_from QualifyingBodilyUnion = Some AffinityTie" |
 "derived_tie_from PresentMarriageAgreement = Some AffinityTie" |
 "derived_tie_from ValidBetrothal = Some PublicHonestyTie" |
 "derived_tie_from NoCompletedGround = None"
lemma bodily_union_present_marital_agreement_and_a_valid_betrothal_support_different_grounds_in_the_reply:
 "derived_tie_from QualifyingBodilyUnion = Some AffinityTie \<and>
  derived_tie_from PresentMarriageAgreement = Some AffinityTie \<and>
  derived_tie_from ValidBetrothal = Some PublicHonestyTie \<and> derived_tie_from NoCompletedGround = None"
 by simp

lemma the_rule_about_a_valid_betrothal_distinguishes_an_existing_bar_from_a_condition_without_a_present_impeding_effect:
  fixes voidPromise validMinorPromise :: "'e"
    and validBetrothal publicHonesty :: "'e \<Rightarrow> bool"
  assumes "\<not> validBetrothal voidPromise"
      "validBetrothal validMinorPromise"
      "(\<forall> x. publicHonesty x \<longleftrightarrow> validBetrothal x)"
  shows "\<not> publicHonesty voidPromise \<and> publicHonesty validMinorPromise"
  using assms by blast

end
