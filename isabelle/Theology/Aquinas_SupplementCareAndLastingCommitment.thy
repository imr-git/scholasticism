theory Aquinas_SupplementCareAndLastingCommitment
  imports Aquinas_SupplementWeddingSeasons
begin

lemma membership_in_a_list_containing_ceremonial_rules_does_not_make_every_item_ceremonial:
  fixes first second :: "'e"
    and appearsInActs ceremonial :: "'e \<Rightarrow> bool"
  assumes "appearsInActs first \<and> ceremonial first"
      "appearsInActs second \<and> \<not> ceremonial second"
  shows "\<not> ((\<forall> x. appearsInActs x \<longrightarrow> ceremonial x)) \<and> ((\<exists> x. appearsInActs x \<and> ceremonial x))"
  using assms by blast

lemma omission_from_positive_law_proves_conformity_to_natural_law_only_if_all_positive_laws_faithfully_enforce_every_natural_prohibition:
  fixes act :: "'e"
    and legislativelyProhibited contraryToNaturalLaw :: "'e \<Rightarrow> bool"
  assumes "\<not> legislativelyProhibited act"
      "(\<forall> x. contraryToNaturalLaw x \<longrightarrow> legislativelyProhibited x)"
  shows "\<not> contraryToNaturalLaw act"
  using assms by blast

lemma permission_for_commitment_of_long_duration_does_not_imply_the_sufficiency_of_a_shorter_term_for_a_long_lasting_end:
  fixes durationOfCare shortTerm :: "nat"
  assumes "shortTerm < durationOfCare"
  shows "\<not> durationOfCare \<le> shortTerm"
  using assms by arith

lemma a_claim_confined_to_service_cannot_entail_a_private_right_over_every_use_of_the_person:
  fixes claimant person :: "'e"
    and historicalClaimOfService unlimitedClaim :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "historicalClaimOfService claimant person"
      "\<not> unlimitedClaim claimant person"
  shows "\<not> ((\<forall> x y. historicalClaimOfService x y \<longrightarrow> unlimitedClaim x y))"
  using assms by blast

lemma a_limited_marital_claim_is_not_transferable_to_an_act_that_defeats_the_purpose_limiting_that_claim:
  fixes proposedAct :: "'e"
    and withinMarriageScope transferable :: "'e \<Rightarrow> bool"
  assumes "\<not> withinMarriageScope proposedAct"
      "(\<forall> x. transferable x \<longrightarrow> withinMarriageScope x)"
  shows "\<not> transferable proposedAct"
  using assms by blast

lemma the_contrarys_inference_from_a_disability_of_children_to_a_judgment_of_the_adult_act_depends_on_a_contested_law_to_morality_premise:
  fixes union :: "'e"
    and legalDisadvantageOfChildren wrongInSource :: "'e \<Rightarrow> bool"
  assumes "legalDisadvantageOfChildren union"
      "(\<forall> x. legalDisadvantageOfChildren x \<longrightarrow> wrongInSource x)"
  shows "wrongInSource union"
  using assms by blast

lemma the_argument_from_a_natural_institution_depends_on_its_claim_of_necessity_for_the_relevant_end:
  fixes arrangement :: "'e"
    and outsideInstitution meetsNecessaryConditionsForEnd :: "'e \<Rightarrow> bool"
  assumes "outsideInstitution arrangement"
      "(\<forall> x. outsideInstitution x \<longrightarrow> \<not> meetsNecessaryConditionsForEnd x)"
  shows "\<not> meetsNecessaryConditionsForEnd arrangement"
  using assms by blast

lemma a_shorter_commitment_cannot_cover_all_the_times_when_nurture_and_instruction_are_required:
  fixes end_of_commitment end_of_care :: nat
  assumes "end_of_commitment < end_of_care"
  shows "\<not> (\<forall>t. t < end_of_care \<longrightarrow> t < end_of_commitment)"
  using assms by (meson less_irrefl)

lemma a_shared_pastoral_reason_for_listing_two_practices_is_compatible_with_different_underlying_norms:
  fixes first second :: "'e"
    and disputedBetweenCommunities ceremonial :: "'e \<Rightarrow> bool"
  assumes "disputedBetweenCommunities first \<and> disputedBetweenCommunities second"
      "ceremonial first \<and> \<not> ceremonial second"
  shows "(disputedBetweenCommunities first \<and> disputedBetweenCommunities second) \<and> first \<noteq> second"
  using assms by auto

lemma a_historical_positive_enactment_can_exemplify_the_authors_claim_that_positive_judgment_departs_from_natural_reason:
  fixes statute :: "'e"
    and enacted conformsToNaturalReason :: "'e \<Rightarrow> bool"
  assumes "enacted statute \<and> \<not> conformsToNaturalReason statute"
  shows "\<not> ((\<forall> x. enacted x \<longrightarrow> conformsToNaturalReason x))"
  using assms by blast

lemma where_a_use_has_a_minimum_required_duration_the_permission_for_a_long_term_need_not_extend_to_a_short_one:
  fixes needed long short :: "nat"
  assumes "needed \<le> long"
      "short < needed"
  shows "needed \<le> long \<and> \<not> needed \<le> short"
  using assms by arith

lemma absence_of_one_kind_of_injustice_does_not_settle_temperance_the_scope_of_service_or_a_childs_distinct_interest:
  fixes ownFood service futureChild :: "'e"
    and harmsOther violatesVirtue confersSexualClaim childInterestAffected :: "'e \<Rightarrow> bool"
  assumes "\<not> harmsOther ownFood \<and> violatesVirtue ownFood"
      "\<not> confersSexualClaim service"
      "childInterestAffected futureChild"
  shows "\<not> ((\<forall> x. \<not> harmsOther x \<longrightarrow> \<not> violatesVirtue x)) \<and> \<not> confersSexualClaim service \<and> childInterestAffected futureChild"
  using assms by blast

lemma a_purpose_limited_claim_cannot_authorize_its_holder_to_dispose_of_a_person_in_a_way_opposed_to_that_purpose:
  fixes alienation :: "'e"
    and compatibleWithMarriage authorizedByMaritalClaim :: "'e \<Rightarrow> bool"
  assumes "\<not> compatibleWithMarriage alienation"
      "(\<forall> x. authorizedByMaritalClaim x \<longrightarrow> compatibleWithMarriage x)"
  shows "\<not> authorizedByMaritalClaim alienation"
  using assms by blast

end
