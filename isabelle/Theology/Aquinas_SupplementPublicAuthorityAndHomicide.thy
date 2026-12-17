theory Aquinas_SupplementPublicAuthorityAndHomicide
  imports Aquinas_SupplementPaulinePrivilegeAndBond
begin

lemma a_law_assigning_a_penalty_does_not_make_a_private_person_its_authorized_executor:
  fixes husband :: "'e"
    and authorizedOfficial justifiedExecution :: "'e \<Rightarrow> bool"
  assumes "\<not> authorizedOfficial husband"
      "(\<forall> x. justifiedExecution x \<longrightarrow> authorizedOfficial x)"
  shows "\<not> justifiedExecution husband"
  using assms by blast

lemma a_claim_of_delegation_supports_authority_only_if_the_law_really_assigned_an_office:
  fixes spouse :: "'e"
    and formalCommission holdsOffice :: "'e \<Rightarrow> bool"
  assumes "formalCommission spouse"
      "(\<forall> x. formalCommission x \<longrightarrow> holdsOffice x)"
  shows "holdsOffice spouse"
  using assms by blast

lemma absence_of_one_ecclesiastical_penalty_cannot_alone_ground_a_moral_permission:
  fixes act :: "'e"
    and excludedPenalty morallyPermitted :: "'e \<Rightarrow> bool"
  assumes "excludedPenalty act"
      "\<not> morallyPermitted act"
  shows "\<not> ((\<forall> x. excludedPenalty x \<longrightarrow> morallyPermitted x))"
  using assms by blast

lemma a_responsibility_to_correct_implies_no_authority_beyond_what_is_needed_for_correction:
  fixes penalty :: "'e"
    and allowsAmendment withinCorrectiveOffice :: "'e \<Rightarrow> bool"
  assumes "\<not> allowsAmendment penalty"
      "(\<forall> p. withinCorrectiveOffice p \<longrightarrow> allowsAmendment p)"
  shows "\<not> withinCorrectiveOffice penalty"
  using assms by blast

lemma lack_of_temporal_penal_jurisdiction_in_an_ecclesial_office_precludes_deriving_that_jurisdiction_from_membership:
  fixes ecclesialMember :: "'e"
    and membership temporalAuthority :: "'e \<Rightarrow> bool"
  assumes "membership ecclesialMember \<and> \<not> temporalAuthority ecclesialMember"
  shows "\<not> ((\<forall> x. membership x \<longrightarrow> temporalAuthority x))"
  using assms by blast

lemma equal_standing_in_marriage_and_absence_of_authority_in_one_spouse_exclude_a_private_power_in_the_other_on_the_same_ground:
  fixes husband wife :: "'e"
    and privatelyAuthorized :: "'e \<Rightarrow> bool"
  assumes "\<not> privatelyAuthorized wife"
      "privatelyAuthorized husband \<longleftrightarrow> privatelyAuthorized wife"
  shows "\<not> privatelyAuthorized husband"
  using assms by blast

lemma a_private_spouse_without_judicial_office_cannot_act_as_the_other_spouses_penal_judge:
  fixes spouse :: "'e"
    and judicialOffice mayExecuteSentence :: "'e \<Rightarrow> bool"
  assumes "\<not> judicialOffice spouse"
      "(\<forall> x. mayExecuteSentence x \<longrightarrow> judicialOffice x)"
  shows "\<not> mayExecuteSentence spouse"
  using assms by blast

lemma nonimposition_of_a_penalty_is_logically_distinct_from_a_public_commission_to_act:
  fixes historicalCase :: "'e"
    and sanctionWithheld commissioned :: "'e \<Rightarrow> bool"
  assumes "sanctionWithheld historicalCase \<and> \<not> commissioned historicalCase"
  shows "\<not> ((\<forall> x. sanctionWithheld x \<longrightarrow> commissioned x))"
  using assms by blast

lemma freedom_from_excommunication_cannot_establish_freedom_from_every_form_of_blame:
  fixes act :: "'e"
    and subjectToExcommunication blameworthy :: "'e \<Rightarrow> bool"
  assumes "\<not> subjectToExcommunication act \<and> blameworthy act"
  shows "\<not> ((\<forall> x. \<not> subjectToExcommunication x \<longrightarrow> \<not> blameworthy x))"
  using assms by blast

lemma a_household_office_limited_to_amendment_can_never_authorize_killing:
  fixes penalty :: "'e"
    and householdCompetence permitsFutureAmendment :: "'e \<Rightarrow> bool"
  assumes "\<not> permitsFutureAmendment penalty"
      "(\<forall> p. householdCompetence p \<longrightarrow> permitsFutureAmendment p)"
  shows "\<not> householdCompetence penalty"
  using assms by blast

lemma a_comparison_with_adultery_does_not_obtain_the_same_penalty_without_a_uniform_rule_of_proportionality:
  fixes homicide adultery :: "'e"
    and directness :: "'e \<Rightarrow> nat"
    and impedesRemarriage :: "'e \<Rightarrow> bool"
  assumes "directness homicide < directness adultery"
      "\<not> impedesRemarriage adultery"
      "(\<forall> x y. directness x < directness y \<longrightarrow> impedesRemarriage x \<longrightarrow> impedesRemarriage y)"
  shows "\<not> impedesRemarriage homicide"
  using assms by blast

lemma the_objection_from_matricide_requires_the_statutory_consequence_to_track_only_absolute_gravity:
  fixes matricide spousalHomicide :: "'e"
    and gravity :: "'e \<Rightarrow> nat"
    and penalBar :: "'e \<Rightarrow> bool"
  assumes "gravity spousalHomicide < gravity matricide"
      "\<not> penalBar matricide"
      "(\<forall> x y. gravity x < gravity y \<longrightarrow> penalBar x \<longrightarrow> penalBar y)"
  shows "\<not> penalBar spousalHomicide"
  using assms by blast

lemma a_comparison_of_two_crimes_by_gravity_is_incomplete_if_the_statute_depends_on_the_perpetrators_own_marital_bond:
  fixes ownBond otherBond :: "'e"
    and gravity :: "'e \<Rightarrow> nat"
    and carriesBar :: "'e \<Rightarrow> bool"
  assumes "gravity ownBond < gravity otherBond"
      "\<not> carriesBar otherBond"
      "(\<forall> x y. gravity x < gravity y \<longrightarrow> carriesBar x \<longrightarrow> carriesBar y)"
  shows "\<not> carriesBar ownBond"
  using assms by blast

lemma pardon_of_guilt_ends_a_penalty_only_if_the_penalty_requires_continuing_guilt:
  fixes offender :: "'e"
    and guiltRemains penalBarRemains :: "'e \<Rightarrow> bool"
  assumes "\<not> guiltRemains offender"
      "(\<forall> x. penalBarRemains x \<longrightarrow> guiltRemains x)"
  shows "\<not> penalBarRemains offender"
  using assms by blast

lemma the_canon_reported_by_lombard_couples_an_obligation_of_penance_with_a_marriage_prohibition:
  fixes person :: "'e"
    and guiltyOfSpousalHomicide mustDoPenance prohibitedMarriage :: "'e \<Rightarrow> bool"
  assumes "guiltyOfSpousalHomicide person"
      "(\<forall> x. guiltyOfSpousalHomicide x \<longrightarrow> mustDoPenance x \<and> prohibitedMarriage x)"
  shows "mustDoPenance person \<and> prohibitedMarriage person"
  using assms by blast

lemma the_specific_penalty_follows_from_the_proposed_principle_that_a_sanction_corresponds_to_the_injured_good:
  fixes offense :: "'e"
    and directedAgainstMarriage marriageRestriction :: "'e \<Rightarrow> bool"
  assumes "directedAgainstMarriage offense"
      "(\<forall> x. directedAgainstMarriage x \<longrightarrow> marriageRestriction x)"
  shows "marriageRestriction offense"
  using assms by blast

lemma the_sources_two_answers_distinguish_an_exception_to_the_generalization_and_an_offense_against_the_substance_of_the_bond:
  fixes adulterousCase spousalHomicide :: "'e"
    and adultery canBeDiriment affectsSubstance :: "'e \<Rightarrow> bool"
  assumes "adultery adulterousCase \<and> canBeDiriment adulterousCase"
      "affectsSubstance spousalHomicide"
      "\<not> affectsSubstance adulterousCase"
  shows "\<not> ((\<forall> x. adultery x \<longrightarrow> \<not> canBeDiriment x)) \<and> ((\<exists> x y. affectsSubstance x \<and> \<not> affectsSubstance y))"
  using assms by blast

lemma different_deterrent_priorities_can_support_a_marriage_restriction_without_ranking_the_offense_above_every_other_homicide:
  fixes one other :: "'e"
    and gravity inclinationToAct :: "'e \<Rightarrow> nat"
  assumes "gravity one < gravity other"
      "inclinationToAct other < inclinationToAct one"
  shows "\<not> ((\<forall> x y. gravity x < gravity y \<longrightarrow> inclinationToAct x \<le> inclinationToAct y))"
  using assms by (meson leD)

lemma the_specific_statutory_ground_is_an_offense_against_the_perpetrators_own_marriage:
  fixes ownMarriage otherMarriage :: "'e"
    and attacksOwnBond :: "'e \<Rightarrow> bool"
  assumes "attacksOwnBond ownMarriage \<and> \<not> attacksOwnBond otherMarriage"
  shows "ownMarriage \<noteq> otherMarriage"
  using assms by auto

lemma restored_grace_does_not_entail_restoration_to_an_earlier_office_or_the_removal_of_every_temporal_consequence:
  fixes penitent :: "'e"
    and restoredGrace recoveredFormerDignity :: "'e \<Rightarrow> bool"
  assumes "restoredGrace penitent \<and> \<not> recoveredFormerDignity penitent"
  shows "\<not> ((\<forall> x. restoredGrace x \<longrightarrow> recoveredFormerDignity x))"
  using assms by blast

end
