theory Aquinas_SupplementProcedureAndPublicRecord
  imports Aquinas_SupplementPermissionAndGrounds
begin

lemma the_claim_that_every_wrong_can_be_undone_by_its_author_conflicts_with_an_irrevocable_writ:
  fixes writ :: "'e"
    and wrong retractable :: "'e \<Rightarrow> bool"
  assumes "wrong writ"
      "\<not> retractable writ"
  shows "\<not> ((\<forall> e. wrong e \<longrightarrow> retractable e))"
  using assms by blast

lemma a_lasting_duty_to_forgive_does_not_of_itself_confer_power_to_revoke_a_statutory_consequence:
  fixes caseOfDismissal :: "'e"
    and forgive revokeConsequence :: "'e \<Rightarrow> bool"
  assumes "forgive caseOfDismissal \<and> \<not> revokeConsequence caseOfDismissal"
  shows "\<not> ((\<forall> c. forgive c \<longrightarrow> revokeConsequence c))"
  using assms by blast

lemma a_prohibition_triggered_only_by_a_further_union_is_inapplicable_between_dismissal_and_that_union:
  fixes intermediate :: "'e"
    and barred newUnion :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. barred x \<longrightarrow> newUnion x)"
      "\<not> newUnion intermediate"
  shows "\<not> barred intermediate"
  using assms by blast

lemma a_stated_prohibition_on_return_blocks_the_proposed_reconciliation_in_its_statutory_case:
  fixes priorHusband :: "'e"
    and underReturnBar mayTakeBack :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. underReturnBar p \<longrightarrow> \<not> mayTakeBack p)"
      "underReturnBar priorHusband"
  shows "\<not> mayTakeBack priorHusband"
  using assms by blast

datatype interval_after_writ = BeforeAnotherUnion | AfterAnotherUnion
datatype rationale_for_return_bar = ConsequenceOfAnotherUnion | DeterrenceAtDismissal
fun prior_husband_barred :: "rationale_for_return_bar \<Rightarrow> interval_after_writ \<Rightarrow> bool" where
 "prior_husband_barred ConsequenceOfAnotherUnion BeforeAnotherUnion = False" |
 "prior_husband_barred ConsequenceOfAnotherUnion AfterAnotherUnion = True" |
 "prior_husband_barred DeterrenceAtDismissal s = True"
lemma the_two_readings_bar_return_after_a_later_union_and_diverge_in_the_interval_after_dismissal:
 "(\<forall>r. prior_husband_barred r AfterAnotherUnion) \<and> prior_husband_barred ConsequenceOfAnotherUnion BeforeAnotherUnion \<noteq> prior_husband_barred DeterrenceAtDismissal BeforeAnotherUnion"
proof
  show "\<forall>r. prior_husband_barred r AfterAnotherUnion"
  proof
    fix r
    show "prior_husband_barred r AfterAnotherUnion" by (cases r) simp_all
  qed
  show "prior_husband_barred ConsequenceOfAnotherUnion BeforeAnotherUnion \<noteq> prior_husband_barred DeterrenceAtDismissal BeforeAnotherUnion" by simp
qed

lemma a_rule_intended_to_deter_dismissal_can_make_its_consequence_irrevocable_even_for_a_regretful_husband:
  fixes husband :: "'e"
    and dismissed regrets canReverse :: "'e \<Rightarrow> bool"
  assumes "dismissed husband \<and> regrets husband"
      "(\<forall> h. dismissed h \<longrightarrow> \<not> canReverse h)"
  shows "regrets husband \<and> \<not> canReverse husband"
  using assms by blast

lemma releasing_a_grudge_and_removing_a_divinely_fixed_penalty_are_distinct_acts_in_the_sources_analysis:
  fixes grudge penalty :: "'e"
    and canRelease :: "'e \<Rightarrow> bool"
  assumes "canRelease grudge"
      "\<not> canRelease penalty"
  shows "grudge \<noteq> penalty"
  using assms by auto

lemma the_malachi_reading_locates_hostility_immediately_before_dismissal_in_the_granted_argument:
  fixes verse dismissal :: "'e"
    and mentionsHatred licensesOnHostility :: "'e \<Rightarrow> bool"
    and citedFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "mentionsHatred verse \<and> citedFor verse dismissal"
      "(\<forall> v d. mentionsHatred v \<longrightarrow> citedFor v d \<longrightarrow> licensesOnHostility d)"
  shows "licensesOnHostility dismissal"
  using assms by blast

lemma the_deuteronomic_construction_distinguishes_a_cited_ground_from_the_loss_of_favor_it_occasions:
  fixes ground :: "'e"
    and groundForLoss supportsHostilityReading :: "'e \<Rightarrow> bool"
  assumes "groundForLoss ground"
      "(\<forall> g. groundForLoss g \<longrightarrow> supportsHostilityReading g)"
  shows "supportsHostilityReading ground"
  using assms by blast

lemma priority_by_opposition_to_a_marital_good_does_not_determine_proximity_in_a_causal_sequence:
  fixes defect hatred :: "'e"
    and directlyOpposesEnd immediateMotive :: "'e \<Rightarrow> bool"
  assumes "directlyOpposesEnd defect \<and> \<not> immediateMotive defect"
      "immediateMotive hatred"
  shows "(\<not> ((\<forall> x. directlyOpposesEnd x \<longrightarrow> immediateMotive x))) \<and> defect \<noteq> hatred"
  using assms by auto

lemma taking_hostility_alone_as_a_sufficient_ground_would_include_the_objectors_case_of_hostility_toward_virtue:
  fixes virtueCase :: "'e"
    and hated justifiedGround :: "'e \<Rightarrow> bool"
  assumes "hated virtueCase \<and> \<not> justifiedGround virtueCase"
  shows "\<not> ((\<forall> x. hated x \<longrightarrow> justifiedGround x))"
  using assms by blast

lemma the_personal_bar_for_a_false_accusation_supplies_a_counterexample_to_unrestricted_sufficiency_of_hostility:
  fixes accuser :: "'e"
    and hostile mayDismiss :: "'e \<Rightarrow> bool"
  assumes "hostile accuser \<and> \<not> mayDismiss accuser"
  shows "\<not> ((\<forall> x. hostile x \<longrightarrow> mayDismiss x))"
  using assms by blast

lemma the_narrower_account_of_remote_grounds_requires_both_later_onset_and_an_impediment_to_offspring:
  fixes groundCase :: "'e"
    and bodilyOrBehavioral aroseAfter impedesOffspring :: "'e \<Rightarrow> bool"
  assumes "bodilyOrBehavioral groundCase \<and> \<not> aroseAfter groundCase"
  shows "((\<forall> x. (bodilyOrBehavioral x \<and> aroseAfter x \<and> impedesOffspring x) \<longrightarrow> bodilyOrBehavioral x)) \<and> \<not> ((\<forall> x. bodilyOrBehavioral x \<longrightarrow> (aroseAfter x \<and> impedesOffspring x)))"
  using assms by blast

lemma a_condition_that_generates_hostility_precedes_the_immediate_motive_in_the_sources_sequence:
  fixes condition host dismissal :: "'e"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "causes condition host"
      "causes host dismissal"
  shows "(\<exists> intermediate. causes condition intermediate \<and> causes intermediate dismissal)"
  using assms by blast

lemma being_hated_on_an_occasion_does_not_establish_that_a_good_quality_is_an_intrinsic_ground_of_hatred:
  fixes virtue :: "'e"
    and occasion intrinsicallyHateful :: "'e \<Rightarrow> bool"
  assumes "occasion virtue \<and> \<not> intrinsicallyHateful virtue"
  shows "\<not> ((\<forall> x. occasion x \<longrightarrow> intrinsicallyHateful x))"
  using assms by blast

lemma a_penalty_attached_to_a_particular_husband_removes_his_power_under_an_otherwise_applicable_permission:
  fixes accusedFalsely otherPenalCase :: "'e"
    and subjectToPersonalBar permitted :: "'e \<Rightarrow> bool"
  assumes "subjectToPersonalBar accusedFalsely \<and> subjectToPersonalBar otherPenalCase"
      "(\<forall> h. subjectToPersonalBar h \<longrightarrow> \<not> permitted h)"
  shows "\<not> permitted accusedFalsely \<and> \<not> permitted otherPenalCase"
  using assms by blast

lemma a_requirement_to_show_sufficient_grounds_does_not_by_itself_specify_the_level_of_detail_in_the_writ:
  fixes writ :: "'e"
    and attestsSufficiency namesParticulars :: "'e \<Rightarrow> bool"
  assumes "attestsSufficiency writ \<and> \<not> namesParticulars writ"
  shows "\<not> ((\<forall> x. attestsSufficiency x \<longrightarrow> namesParticulars x))"
  using assms by blast

lemma a_writ_with_a_later_legal_use_can_be_purposeful_without_listing_the_specific_reasons:
  fixes writ :: "'e"
    and recordsReasons servesLaterUnion :: "'e \<Rightarrow> bool"
  assumes "servesLaterUnion writ \<and> \<not> recordsReasons writ"
  shows "\<not> ((\<forall> x. servesLaterUnion x \<longrightarrow> recordsReasons x))"
  using assms by blast

lemma an_assertion_that_reasons_were_written_underdetermines_whether_the_document_specified_each_reason:
  fixes general particular :: "'e"
    and recordsReasons namesIndividualGrounds :: "'e \<Rightarrow> bool"
  assumes "recordsReasons general \<and> recordsReasons particular"
      "\<not> namesIndividualGrounds general \<and> namesIndividualGrounds particular"
  shows "\<not> ((\<forall> form. recordsReasons form \<longrightarrow> namesIndividualGrounds form)) \<and> general \<noteq> particular"
  using assms by auto

lemma the_contrary_argument_distinguishes_two_adverse_consequences_of_specifying_the_grounds:
  fixes writ :: "'e"
    and sufficient blocksRemarriage disclosesInjustice :: "'e \<Rightarrow> bool"
  assumes "sufficient writ \<longrightarrow> blocksRemarriage writ"
      "\<not> sufficient writ \<longrightarrow> disclosesInjustice writ"
  shows "blocksRemarriage writ \<or> disclosesInjustice writ"
  using assms by blast

lemma a_general_attestation_can_serve_as_a_credential_and_the_writing_interval_can_permit_counsel_without_disclosure_of_particulars:
  fixes writ :: "'e"
    and generalAttestation itemizedGrounds usableAtRemarriage draftingAllowsCounsel :: "'e \<Rightarrow> bool"
  assumes "generalAttestation writ \<and> \<not> itemizedGrounds writ"
      "generalAttestation writ \<longrightarrow> usableAtRemarriage writ"
      "draftingAllowsCounsel writ"
  shows "(\<exists> w. usableAtRemarriage w \<and> draftingAllowsCounsel w \<and> \<not> itemizedGrounds w)"
  using assms by blast

end
