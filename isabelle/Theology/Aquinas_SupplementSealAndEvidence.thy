theory Aquinas_SupplementSealAndEvidence
  imports Aquinas_SupplementSealAndParticipation
begin

lemma the_superior_power_argument_requires_the_pope_and_the_penitent_to_be_compared_in_the_same_capacity:
  fixes pope penitent :: "'e"
    and canAuthorizeThisCommunication :: "'e \<Rightarrow> bool"
  assumes "\<not> canAuthorizeThisCommunication pope"
      "canAuthorizeThisCommunication penitent \<longrightarrow> canAuthorizeThisCommunication pope"
  shows "\<not> canAuthorizeThisCommunication penitent"
  using assms by blast

lemma an_individual_cannot_waive_the_common_rule_on_the_assumption_that_authorization_changes_the_rule_itself:
  fixes permission :: "'e"
    and changesCommonRule lawfulIndividualAct :: "'e \<Rightarrow> bool"
  assumes "changesCommonRule permission"
      "(\<forall> x. lawfulIndividualAct x \<longrightarrow> \<not> changesCommonRule x)"
  shows "\<not> lawfulIndividualAct permission"
  using assms by blast

lemma a_false_claim_of_permission_can_produce_impunity_only_if_claiming_it_suffices_as_evidence:
  fixes falseClaim :: "'e"
    and claimsPermission hasAdequateEvidence acceptedDefense :: "'e \<Rightarrow> bool"
  assumes "claimsPermission falseClaim"
      "\<not> hasAdequateEvidence falseClaim"
      "(\<forall> x. claimsPermission x \<longrightarrow> acceptedDefense x)"
  shows "acceptedDefense falseClaim \<and> \<not> hasAdequateEvidence falseClaim"
  using assms by blast

lemma further_publication_would_follow_only_if_the_new_hearer_acquired_unrestricted_liberty:
  fixes recipient :: "'e"
    and hearsThroughPermission mayPublish :: "'e \<Rightarrow> bool"
  assumes "hearsThroughPermission recipient"
      "(\<forall> x. hearsThroughPermission x \<longrightarrow> mayPublish x)"
  shows "mayPublish recipient"
  using assms by blast

lemma the_historical_referral_letter_supplies_a_case_of_communication_with_the_penitents_will:
  fixes referral :: "'e"
    and penitentConsents lawfullyCommunicates :: "'e \<Rightarrow> bool"
  assumes "penitentConsents referral"
      "lawfullyCommunicates referral"
  shows "(\<exists> x. penitentConsents x \<and> lawfullyCommunicates x)"
  using assms by blast

lemma the_argument_by_agency_requires_the_priest_to_be_communicating_on_the_penitents_behalf:
  fixes penitent priest :: "'e"
    and mayDiscloseOwn :: "'e \<Rightarrow> bool"
    and communicatesFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and authorizedAgent :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "mayDiscloseOwn penitent"
      "communicatesFor priest penitent"
      "(\<forall> x y. mayDiscloseOwn y \<longrightarrow> communicatesFor x y \<longrightarrow> authorizedAgent x y)"
  shows "authorizedAgent priest penitent"
  using assms by blast

lemma an_informants_ability_to_create_another_source_is_distinct_from_a_superiors_authority:
  fixes penitent pope :: "'e"
    and canSupplyIndependentCommunication :: "'e \<Rightarrow> bool"
  assumes "canSupplyIndependentCommunication penitent"
      "\<not> canSupplyIndependentCommunication pope"
  shows "penitent \<noteq> pope"
  using assms by metis

lemma the_continuing_confessional_restriction_is_compatible_with_an_independent_permission_in_the_medieval_model:
  fixes caseOfPermission :: "'e"
    and sacramentalSourceRestricted ordinarySourceAuthorized :: "'e \<Rightarrow> bool"
  assumes "sacramentalSourceRestricted caseOfPermission"
      "ordinarySourceAuthorized caseOfPermission"
  shows "(\<exists> x. sacramentalSourceRestricted x \<and> ordinarySourceAuthorized x)"
  using assms by blast

lemma a_claim_without_proof_cannot_satisfy_the_burden_assigned_to_the_accused_minister:
  fixes claim :: "'e"
    and evidenced acceptedAsConsent :: "'e \<Rightarrow> bool"
  assumes "\<not> evidenced claim"
      "(\<forall> x. acceptedAsConsent x \<longrightarrow> evidenced x)"
  shows "\<not> acceptedAsConsent claim"
  using assms by blast

lemma a_limited_recipient_can_participate_in_a_confidential_act_without_having_permission_to_publish:
  fixes hearer :: "'e"
    and participatesInConfidence unrestrictedRelease mayPublish :: "'e \<Rightarrow> bool"
  assumes "participatesInConfidence hearer"
      "\<not> unrestrictedRelease hearer"
      "(\<forall> x. participatesInConfidence x \<longrightarrow> mayPublish x \<longrightarrow> unrestrictedRelease x)"
  shows "\<not> mayPublish hearer"
  using assms by blast

lemma a_rule_indexed_only_by_content_would_forbid_every_report_of_a_fact_once_confessed:
  fixes fact :: "'e"
    and onceConfessed externallyReportable :: "'e \<Rightarrow> bool"
  assumes "onceConfessed fact"
      "(\<forall> f. onceConfessed f \<longrightarrow> \<not> externallyReportable f)"
  shows "\<not> externallyReportable fact"
  using assms by blast

lemma an_unqualified_promise_about_content_would_survive_later_independent_learning:
  fixes fact :: "'e"
    and promisedAbsoluteSilence learnedElsewhere mayReportExternally :: "'e \<Rightarrow> bool"
  assumes "promisedAbsoluteSilence fact"
      "learnedElsewhere fact"
      "(\<forall> f. promisedAbsoluteSilence f \<longrightarrow> \<not> mayReportExternally f)"
  shows "learnedElsewhere fact \<and> \<not> mayReportExternally fact"
  using assms by blast

lemma a_more_dignified_mode_would_eliminate_a_second_mode_only_under_an_absorption_principle:
  fixes fact :: "'e"
    and knownSacramentally knownIndependently :: "'e \<Rightarrow> bool"
  assumes "knownSacramentally fact"
      "(\<forall> f. knownSacramentally f \<longrightarrow> \<not> knownIndependently f)"
  shows "\<not> knownIndependently fact"
  using assms by blast

lemma the_argument_from_scandal_presupposes_an_unqualified_duty_to_avoid_every_such_risk:
  fixes report :: "'e"
    and risksScandal mayBeRequiredByJustice :: "'e \<Rightarrow> bool"
  assumes "risksScandal report"
      "(\<forall> x. risksScandal x \<longrightarrow> \<not> mayBeRequiredByJustice x)"
  shows "\<not> mayBeRequiredByJustice report"
  using assms by blast

lemma a_penitents_confession_does_not_confer_an_authority_to_impose_a_new_command_over_prior_observation:
  fixes penitent :: "'e"
    and privatePerson mayImposeNewObligation superior :: "'e \<Rightarrow> bool"
  assumes "privatePerson penitent"
      "\<not> superior penitent"
      "(\<forall> x. mayImposeNewObligation x \<longrightarrow> superior x)"
  shows "privatePerson penitent \<and> \<not> mayImposeNewObligation penitent"
  using assms by blast

lemma a_later_confession_cannot_cancel_a_duty_of_judgment_on_evidence_already_established_in_the_external_forum:
  fixes caseOfConviction :: "'e"
    and validExternalEvidence dutyOfJudgment laterConfession :: "'e \<Rightarrow> bool"
  assumes "validExternalEvidence caseOfConviction"
      "(\<forall> x. validExternalEvidence x \<longrightarrow> dutyOfJudgment x)"
      "laterConfession caseOfConviction"
  shows "dutyOfJudgment caseOfConviction \<and> laterConfession caseOfConviction"
  using assms by blast

lemma asserting_an_independent_eyewitness_source_need_not_assert_a_confessional_source:
  fixes statement :: "'e"
    and professesSight professesConfessionalHearing :: "'e \<Rightarrow> bool"
  assumes "professesSight statement"
      "\<not> professesConfessionalHearing statement"
  shows "\<not> ((\<forall> x. professesSight x \<longrightarrow> professesConfessionalHearing x))"
  using assms by blast

lemma a_duty_never_to_reveal_the_confessional_source_does_not_identify_speech_on_an_independent_source_with_that_revelation:
  fixes report :: "'e"
    and identifiesConfessionalSource restsOnIndependentEvidence :: "'e \<Rightarrow> bool"
  assumes "restsOnIndependentEvidence report"
      "\<not> identifiesConfessionalSource report"
  shows "(\<exists> x. restsOnIndependentEvidence x \<and> \<not> identifiesConfessionalSource x)"
  using assms by blast

lemma coexistence_of_two_ways_of_knowing_excludes_their_logical_opposition:
  fixes fact :: "'e"
    and knownAsMinister knownBySight :: "'e \<Rightarrow> bool"
  assumes "knownAsMinister fact"
      "knownBySight fact"
  shows "\<not> ((\<forall> f. knownAsMinister f \<longrightarrow> \<not> knownBySight f))"
  using assms by blast

lemma avoiding_scandal_and_maintaining_justice_can_both_constrain_a_report_based_on_external_evidence:
  fixes report :: "'e"
    and independentlyGrounded justiceRequires mustMinimizeScandal :: "'e \<Rightarrow> bool"
  assumes "independentlyGrounded report"
      "justiceRequires report"
      "(\<forall> x. independentlyGrounded x \<longrightarrow> justiceRequires x \<longrightarrow> mustMinimizeScandal x)"
  shows "justiceRequires report \<and> mustMinimizeScandal report"
  using assms by blast

end
