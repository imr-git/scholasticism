theory Aquinas_SupplementRightsAfterContract
  imports Aquinas_SupplementServitudeAndMaritalChoice
begin

lemma avoiding_the_spouses_obligations_by_a_self_sale_would_make_it_void_if_the_new_claim_displaced_every_earlier_claim:
  fixes sale :: "'e"
    and prejudices intendedFraud voidTransaction :: "'e \<Rightarrow> bool"
  assumes "intendedFraud sale"
      "(\<forall> x. intendedFraud x \<longrightarrow> prejudices x)"
      "(\<forall> x. prejudices x \<longrightarrow> voidTransaction x)"
  shows "voidTransaction sale"
  using assms by blast

lemma the_preference_for_marriage_and_freedom_annuls_the_whole_sale_only_on_an_unrestricted_rule_for_competing_claims:
  fixes marriage freedom sale :: "'e"
    and favored opposed :: "'e \<Rightarrow> bool"
    and voidTransaction :: "'e \<Rightarrow> bool"
  assumes "favored marriage \<and> favored freedom"
      "opposed sale"
      "(\<forall> x y z. favored x \<longrightarrow> favored y \<longrightarrow> opposed z \<longrightarrow> voidTransaction z)"
  shows "voidTransaction sale"
  using assms by blast

lemma a_symmetric_rule_of_household_competence_would_extend_the_wifes_incapacity_to_the_husband:
  fixes husband wife :: "'e"
    and canMakeTransfer :: "'e \<Rightarrow> bool"
  assumes "\<not> canMakeTransfer wife"
      "canMakeTransfer husband \<longleftrightarrow> canMakeTransfer wife"
  shows "\<not> canMakeTransfer husband"
  using assms by blast

lemma a_hindrance_to_forming_a_union_would_dissolve_it_only_on_a_rule_identifying_prevention_with_destruction:
  fixes laterStatus :: "'e"
    and blocksFormation dissolvesExisting :: "'e \<Rightarrow> bool"
  assumes "blocksFormation laterStatus"
      "(\<forall> x. blocksFormation x \<longrightarrow> dissolvesExisting x)"
  shows "dissolvesExisting laterStatus"
  using assms by blast

lemma the_self_disposal_argument_applies_only_to_a_right_actually_held_by_the_transferor:
  fixes externalService existingMaritalObligation :: "'e"
    and atOwnDisposal transferable :: "'e \<Rightarrow> bool"
  assumes "atOwnDisposal externalService"
      "\<not> atOwnDisposal existingMaritalObligation"
      "(\<forall> r. atOwnDisposal r \<longrightarrow> transferable r)"
  shows "transferable externalService \<and> \<not> atOwnDisposal existingMaritalObligation"
  using assms by blast

lemma the_comparison_with_marriage_without_the_enslavers_permission_presupposes_reciprocal_independence_in_the_two_named_domains:
  fixes enteringMarriage promisingService :: "'e"
    and independentOfOtherConsent :: "'e \<Rightarrow> bool"
  assumes "independentOfOtherConsent enteringMarriage"
      "independentOfOtherConsent enteringMarriage \<longrightarrow> independentOfOtherConsent promisingService"
  shows "independentOfOtherConsent enteringMarriage \<and> independentOfOtherConsent promisingService"
  using assms by blast

lemma a_husbands_fraudulent_self_sale_can_cost_him_freedom_without_conferring_a_right_to_withhold_what_is_already_owed:
  fixes husband :: "'e"
    and losesFreedom stillOwes releasedFromDuty :: "'e \<Rightarrow> bool"
  assumes "losesFreedom husband"
      "stillOwes husband"
      "(\<forall> x. releasedFromDuty x \<longrightarrow> \<not> stillOwes x)"
  shows "losesFreedom husband \<and> \<not> releasedFromDuty husband"
  using assms by blast

lemma a_conflicting_command_is_defeated_at_the_existing_marital_duty_without_cancelling_every_other_service:
  fixes marital ordinaryService :: "'e"
    and dueToSpouse serviceOrdered mustComply :: "'e \<Rightarrow> bool"
  assumes "dueToSpouse marital \<and> serviceOrdered marital"
      "serviceOrdered ordinaryService \<and> \<not> dueToSpouse ordinaryService"
      "(\<forall> x. dueToSpouse x \<longrightarrow> serviceOrdered x \<longrightarrow> \<not> mustComply x)"
  shows "\<not> mustComply marital \<and> ((\<exists> x. serviceOrdered x \<and> \<not> dueToSpouse x))"
  using assms by blast

lemma the_sources_reciprocal_marital_right_and_its_asymmetric_rule_for_domestic_administration_have_different_subject_matter:
  fixes marriageAct management :: "'e"
    and symmetric subjectToHouseholdHierarchy :: "'e \<Rightarrow> bool"
  assumes "symmetric marriageAct \<and> \<not> subjectToHouseholdHierarchy marriageAct"
      "subjectToHouseholdHierarchy management \<and> \<not> symmetric management"
  shows "((\<exists> x. symmetric x \<and> \<not> subjectToHouseholdHierarchy x)) \<and> ((\<exists> x. subjectToHouseholdHierarchy x \<and> \<not> symmetric x))"
  using assms by blast

lemma a_condition_which_prevents_the_start_of_a_lifelong_bond_need_not_terminate_one_already_formed:
  fixes bond :: "'e"
    and blockedAtFormation validAtFormation persistsAfterLaterStatus :: "'e \<Rightarrow> bool"
  assumes "validAtFormation bond \<and> persistsAfterLaterStatus bond"
      "blockedAtFormation bond"
  shows "((\<exists> x. blockedAtFormation x \<and> persistsAfterLaterStatus x)) \<and> \<not> ((\<forall> x. blockedAtFormation x \<longrightarrow> \<not> persistsAfterLaterStatus x))"
  using assms by blast

lemma paternal_rank_transfers_to_the_childs_civil_condition_only_if_every_relevant_denominating_feature_follows_rank:
  fixes father mother :: "'e"
    and rank :: "'e \<Rightarrow> nat"
    and follows :: "'e \<Rightarrow> bool"
  assumes "rank mother < rank father"
      "(\<forall> x y. rank x < rank y \<longrightarrow> follows y)"
  shows "follows father"
  using assms by blast

lemma the_objection_from_form_requires_a_rule_that_a_formal_principle_determines_civil_condition:
  fixes father mother :: "'e"
    and givesForm givesMatter determinesCivilCondition :: "'e \<Rightarrow> bool"
  assumes "givesForm father \<and> givesMatter mother"
      "(\<forall> x. givesForm x \<longrightarrow> determinesCivilCondition x)"
  shows "determinesCivilCondition father \<and> givesMatter mother"
  using assms by blast

lemma the_sex_specific_inference_from_resemblance_depends_on_transferring_each_comparison_to_legal_status:
  fixes son daughter father mother :: "'e"
    and resembles takesStatusFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "resembles son father \<and> resembles daughter mother"
      "(\<forall> x y. resembles x y \<longrightarrow> takesStatusFrom x y)"
  shows "takesStatusFrom son father \<and> takesStatusFrom daughter mother"
  using assms by blast

lemma scriptural_genealogical_naming_establishes_a_civil_rule_only_if_both_practices_follow_the_same_parent:
  fixes father :: "'e"
    and namedInGenealogy givesCivilCondition :: "'e \<Rightarrow> bool"
  assumes "namedInGenealogy father"
      "(\<forall> x. namedInGenealogy x \<longrightarrow> givesCivilCondition x)"
  shows "givesCivilCondition father"
  using assms by blast

lemma the_analogy_of_a_crop_sown_on_anothers_land_needs_an_explicit_mapping_between_two_claims:
  fixes landHolder mother :: "'e"
    and propertyRuleSource providesCivilStatus :: "'e \<Rightarrow> bool"
  assumes "propertyRuleSource landHolder"
      "propertyRuleSource landHolder \<longrightarrow> providesCivilStatus mother"
  shows "providesCivilStatus mother"
  using assms by blast

lemma the_mule_comparison_can_support_a_maternal_civil_rule_only_with_an_added_cross_kind_analogy:
  fixes offspring humanChild :: "'e"
    and resemblesDam takesMothersCivilCondition :: "'e \<Rightarrow> bool"
  assumes "resemblesDam offspring"
      "resemblesDam offspring \<longrightarrow> takesMothersCivilCondition humanChild"
  shows "takesMothersCivilCondition humanChild"
  using assms by blast

datatype descent_regime = MaternalCivilLaw | MoreOnerousCustom
datatype paternal_servitude = FreeFather | CountedByCustom | SuperveningWithoutWifesConsent

fun attributed_servile_condition :: "descent_regime \<Rightarrow> bool \<Rightarrow> paternal_servitude \<Rightarrow> bool" where
  "attributed_servile_condition MaternalCivilLaw motherEnslaved father = motherEnslaved" |
  "attributed_servile_condition MoreOnerousCustom True father = True" |
  "attributed_servile_condition MoreOnerousCustom False CountedByCustom = True" |
  "attributed_servile_condition MoreOnerousCustom False FreeFather = False" |
  "attributed_servile_condition MoreOnerousCustom False SuperveningWithoutWifesConsent = False"

lemma the_two_historical_status_regimes_agree_for_an_enslaved_mother_but_differ_for_prior_paternal_servitude:
  "(\<forall>regime father. attributed_servile_condition regime True father) \<and>
   \<not> attributed_servile_condition MaternalCivilLaw False CountedByCustom \<and>
   attributed_servile_condition MoreOnerousCustom False CountedByCustom \<and>
   \<not> attributed_servile_condition MoreOnerousCustom False SuperveningWithoutWifesConsent"
  by (auto split: descent_regime.split; metis attributed_servile_condition.simps(1,2) descent_regime.exhaust)

datatype historical_competing_claim = NoChildClaim | OneChildClaim | SeveralChildrenClaim
datatype historical_resolution = NoAssignment | OneClaimantCompensatesOther | DivideChildrenBetweenClaimants
fun reported_resolution :: "historical_competing_claim \<Rightarrow> historical_resolution" where
  "reported_resolution NoChildClaim = NoAssignment" |
  "reported_resolution OneChildClaim = OneClaimantCompensatesOther" |
  "reported_resolution SeveralChildrenClaim = DivideChildrenBetweenClaimants"

lemma compensation_in_the_single_child_case_and_division_in_the_plural_case_are_different_customary_resolutions:
  "reported_resolution OneChildClaim = OneClaimantCompensatesOther \<and>
   reported_resolution SeveralChildrenClaim = DivideChildrenBetweenClaimants \<and>
   reported_resolution OneChildClaim \<noteq> reported_resolution SeveralChildrenClaim"
  by simp

lemma the_author_treats_bodily_status_as_a_different_basis_of_attribution_from_dignity_in_generation:
  fixes father mother :: "'e"
    and higherRank bodilySource givesCivilStatus :: "'e \<Rightarrow> bool"
  assumes "higherRank father \<and> bodilySource mother"
      "(\<forall> x. bodilySource x \<longrightarrow> givesCivilStatus x)"
  shows "higherRank father \<and> givesCivilStatus mother"
  using assms by blast

lemma the_authors_hylomorphic_premises_route_specific_and_material_features_through_distinct_principles:
  fixes father mother :: "'e"
    and specificFeature materialCondition :: "'f"
    and derivesFrom :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and formalSource materialSource :: "'e \<Rightarrow> bool"
  assumes "formalSource father \<and> materialSource mother"
      "(\<forall> x. formalSource x \<longrightarrow> derivesFrom specificFeature x)"
      "(\<forall> x. materialSource x \<longrightarrow> derivesFrom materialCondition x)"
  shows "derivesFrom specificFeature father \<and> derivesFrom materialCondition mother"
  using assms by blast

lemma a_formal_resemblance_can_hold_together_with_a_different_parent_for_civil_condition:
  fixes father mother :: "'e"
    and resemblesInForm givesCivilStatus :: "'e \<Rightarrow> bool"
  assumes "resemblesInForm father"
      "givesCivilStatus mother"
      "\<not> givesCivilStatus father"
  shows "givesCivilStatus mother \<and> \<not> ((\<forall> x. resemblesInForm x \<longrightarrow> givesCivilStatus x))"
  using assms by blast

lemma the_social_honor_explaining_genealogical_naming_and_the_status_rule_can_point_to_different_parents:
  fixes father mother :: "'e"
    and honorSource namedInGenealogy transmitsCivilStatus :: "'e \<Rightarrow> bool"
  assumes "honorSource father"
      "(\<forall> x. honorSource x \<longrightarrow> namedInGenealogy x)"
      "transmitsCivilStatus mother \<and> \<not> transmitsCivilStatus father"
  shows "namedInGenealogy father \<and> transmitsCivilStatus mother \<and> \<not> ((\<forall> x. namedInGenealogy x \<longrightarrow> transmitsCivilStatus x))"
  using assms by blast

end
