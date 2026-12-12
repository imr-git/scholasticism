theory Aquinas_SupplementReconciliationAfterSentence
  imports Aquinas_SupplementProcedureAndParity
begin

lemma the_argument_from_an_involuntary_obligation_to_continence_requires_treating_an_incidental_obligation_as_unconditional:
  fixes spouse :: "'e"
    and noNewUnion separated boundToContinence :: "'e \<Rightarrow> bool"
  assumes "separated spouse"
      "(\<forall> x. separated x \<longrightarrow> noNewUnion x \<longrightarrow> boundToContinence x)"
      "\<not> boundToContinence spouse"
  shows "\<not> noNewUnion spouse"
  using assms by blast

lemma a_claim_about_the_risk_of_further_wrong_could_authorize_remarriage_only_if_it_overrode_the_claim_of_the_existing_bond:
  fixes person :: "'e"
    and facesRisk mayRemarry :: "'e \<Rightarrow> bool"
  assumes "facesRisk person"
      "(\<forall> x. facesRisk x \<longrightarrow> mayRemarry x)"
  shows "mayRemarry person"
  using assms by blast

lemma release_from_both_shared_life_and_performance_does_not_establish_the_end_of_every_marital_obligation:
  fixes marriage :: "'e"
    and mustCohabit mustPerform bondPersists :: "'e \<Rightarrow> bool"
  assumes "\<not> mustCohabit marriage \<and> \<not> mustPerform marriage"
      "bondPersists marriage"
  shows "\<not> ((\<forall> x. \<not> mustCohabit x \<longrightarrow> \<not> mustPerform x \<longrightarrow> \<not> bondPersists x))"
  using assms by blast

lemma excepting_the_dismissal_does_not_exceptionally_authorize_the_new_union:
  fixes dismissal newContract :: "'e"
    and coveredByException :: "'e \<Rightarrow> bool"
  assumes "coveredByException dismissal \<and> \<not> coveredByException newContract"
  shows "dismissal \<noteq> newContract"
  using assms by auto

lemma pauls_instruction_to_remain_unmarried_applies_to_the_departed_spouse_in_the_case_he_specifies:
  fixes spouse :: "'e"
    and departed isToRemainUnmarried :: "'e \<Rightarrow> bool"
  assumes "departed spouse"
      "(\<forall> x. departed x \<longrightarrow> isToRemainUnmarried x)"
  shows "isToRemainUnmarried spouse"
  using assms by blast

lemma if_an_offense_secured_eligibility_for_a_desired_subsequent_marriage_it_would_confer_a_benefit_through_that_offense:
  fixes offense :: "'e"
    and securesDesiredUnion benefitsFromFault :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. securesDesiredUnion x \<longrightarrow> benefitsFromFault x)"
      "\<not> benefitsFromFault offense"
  shows "\<not> securesDesiredUnion offense"
  using assms by blast

lemma a_special_condition_can_entail_continence_even_if_continence_is_not_required_of_everyone_by_itself:
  fixes spouse :: "'e"
    and cannotResumeUnion forbiddenNewUnion continentByCircumstance :: "'e \<Rightarrow> bool"
  assumes "cannotResumeUnion spouse"
      "forbiddenNewUnion spouse"
      "(\<forall> x. cannotResumeUnion x \<longrightarrow> forbiddenNewUnion x \<longrightarrow> continentByCircumstance x)"
  shows "continentByCircumstance spouse"
  using assms by blast

lemma failure_of_the_predicted_deterrent_does_not_transfer_responsibility_for_one_spouses_offense_to_both:
  fixes guilty other :: "'e"
    and sharesFault :: "'e \<Rightarrow> bool"
  assumes "sharesFault guilty"
      "\<not> sharesFault other"
  shows "((\<exists> x. sharesFault x)) \<and> \<not> ((\<forall> x. sharesFault x))"
  using assms by blast

lemma a_reversal_for_false_testimony_distinguishes_an_obligation_to_perform_from_a_right_to_demand_performance:
  fixes spouse :: "'e"
    and returned mustPerform mayDemand :: "'e \<Rightarrow> bool"
  assumes "returned spouse"
      "(\<forall> p. returned p \<longrightarrow> mustPerform p \<and> \<not> mayDemand p)"
  shows "mustPerform spouse \<and> \<not> mayDemand spouse"
  using assms by blast

lemma the_dismissal_allowed_by_the_gospel_clause_can_coexist_with_a_bar_to_a_new_contract:
  fixes spouse :: "'e"
    and dismissalPermitted remarriagePermitted :: "'e \<Rightarrow> bool"
  assumes "dismissalPermitted spouse"
      "\<not> remarriagePermitted spouse"
  shows "\<not> ((\<forall> x. dismissalPermitted x \<longrightarrow> remarriagePermitted x))"
  using assms by blast

lemma finality_of_the_initial_sentence_bars_reconciliation_only_if_that_sentence_commanded_continuing_separation:
  fixes earlierSentence :: "'e"
    and commandsSeparation incompatibleWithReturn :: "'e \<Rightarrow> bool"
  assumes "commandsSeparation earlierSentence"
      "(\<forall> x. commandsSeparation x \<longrightarrow> incompatibleWithReturn x)"
  shows "incompatibleWithReturn earlierSentence"
  using assms by blast

lemma inability_to_compel_reconciliation_proves_impossibility_only_if_every_permitted_reconciliation_would_be_compulsory:
  fixes spouse :: "'e"
    and mayReconcile canCompel :: "'e \<Rightarrow> bool"
  assumes "\<not> canCompel spouse"
      "(\<forall> x. mayReconcile x \<longrightarrow> canCompel x)"
  shows "\<not> mayReconcile spouse"
  using assms by blast

lemma the_former_sentence_removes_a_duty_to_return_only_if_it_permanently_extinguished_the_injured_spouses_right_of_recall:
  fixes spouse :: "'e"
    and formerSentence rightOfRecall mustReturnIfRecalled :: "'e \<Rightarrow> bool"
  assumes "formerSentence spouse"
      "(\<forall> x. formerSentence x \<longrightarrow> \<not> rightOfRecall x)"
      "(\<forall> x. mustReturnIfRecalled x \<longrightarrow> rightOfRecall x)"
  shows "\<not> mustReturnIfRecalled spouse"
  using assms by blast

lemma lack_of_a_private_right_to_demand_reconciliation_would_exclude_all_remedies_only_if_no_public_officer_could_act_independently:
  fixes caseAtIssue :: "'e"
    and privateRemedy anyRemedy :: "'e \<Rightarrow> bool"
  assumes "\<not> privateRemedy caseAtIssue"
      "(\<forall> x. anyRemedy x \<longrightarrow> privateRemedy x)"
  shows "\<not> anyRemedy caseAtIssue"
  using assms by blast

lemma inability_to_prove_a_preexisting_defense_entails_absence_of_the_right_only_if_proof_is_constitutive_of_that_right:
  fixes defense :: "'e"
    and provable defenseExists :: "'e \<Rightarrow> bool"
  assumes "\<not> provable defense"
      "(\<forall> x. defenseExists x \<longrightarrow> provable x)"
  shows "\<not> defenseExists defense"
  using assms by blast

lemma the_two_options_in_pauls_instruction_include_reconciliation_as_an_available_course:
  fixes spouse :: "'e"
    and separated mayReconcile mayRemainUnmarried :: "'e \<Rightarrow> bool"
  assumes "separated spouse"
      "(\<forall> x. separated x \<longrightarrow> mayRemainUnmarried x \<and> mayReconcile x)"
  shows "mayReconcile spouse"
  using assms by blast

lemma the_same_reason_for_permitting_nonseparation_can_support_reconciliation_if_it_remains_present:
  fixes before after :: "'e"
    and sufficientReason mayLiveTogether :: "'e \<Rightarrow> bool"
  assumes "sufficientReason before"
      "sufficientReason before \<longrightarrow> sufficientReason after"
      "(\<forall> x. sufficientReason x \<longrightarrow> mayLiveTogether x)"
  shows "mayLiveTogether after"
  using assms by blast

lemma a_license_to_separate_can_remain_true_even_when_the_spouses_choose_reconciliation:
  fixes caseAtIssue :: "'e"
    and licensedToSeparate reconciled :: "'e \<Rightarrow> bool"
  assumes "licensedToSeparate caseAtIssue"
      "reconciled caseAtIssue"
  shows "\<not> ((\<forall> x. licensedToSeparate x \<longrightarrow> \<not> reconciled x))"
  using assms by blast

lemma cessation_of_guilt_before_god_does_not_itself_prove_remission_of_the_external_penalty_under_human_judgment:
  fixes penitent :: "'e"
    and remainsLiableBeforeGod remainsLiableInCourt :: "'e \<Rightarrow> bool"
  assumes "\<not> remainsLiableBeforeGod penitent"
      "remainsLiableInCourt penitent"
  shows "\<not> ((\<forall> x. \<not> remainsLiableBeforeGod x \<longrightarrow> \<not> remainsLiableInCourt x))"
  using assms by blast

lemma the_preserved_right_of_recall_imposes_return_in_the_historical_case_subject_to_the_exception_of_an_authorized_vow:
  fixes spouse :: "'e"
    and recalled authorizedVow owesReturn :: "'e \<Rightarrow> bool"
  assumes "recalled spouse"
      "\<not> authorizedVow spouse"
      "(\<forall> x. recalled x \<longrightarrow> \<not> authorizedVow x \<longrightarrow> owesReturn x)"
  shows "owesReturn spouse"
  using assms by blast

lemma the_judges_equitable_power_to_act_on_the_judges_own_office_is_distinct_from_the_other_spouses_private_remedy:
  fixes subsequentAdultery :: "'e"
    and privateClaim judicialIntervention equitableConcern :: "'e \<Rightarrow> bool"
  assumes "\<not> privateClaim subsequentAdultery"
      "equitableConcern subsequentAdultery"
      "(\<forall> x. equitableConcern x \<longrightarrow> judicialIntervention x)"
  shows "judicialIntervention subsequentAdultery \<and> \<not> privateClaim subsequentAdultery"
  using assms by blast

lemma a_hidden_prior_offense_can_preserve_a_defense_and_leave_the_claimant_owing_both_forms_of_redress_when_asked:
  fixes claimant :: "'e"
    and defenseExists canProve owesPerformance owesReconciliation :: "'e \<Rightarrow> bool"
  assumes "defenseExists claimant"
      "\<not> canProve claimant"
      "(\<forall> x. defenseExists x \<longrightarrow> owesPerformance x \<and> owesReconciliation x)"
  shows "(defenseExists claimant \<and> \<not> canProve claimant) \<and> owesPerformance claimant \<and> owesReconciliation claimant"
  using assms by blast

end
