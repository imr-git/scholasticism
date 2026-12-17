theory Aquinas_SupplementConfessionConditions
  imports Aquinas_SupplementConfessionNecessity
begin

lemma a_literal_reading_of_recognizing_fault_where_there_is_none_would_allow_an_uncommitted_act_to_be_avowed:
  fixes deed :: "'e"
    and committed mayAvowAsFault :: "'e \<Rightarrow> bool"
  assumes "\<not> committed deed"
      "mayAvowAsFault deed"
  shows "(\<exists> x. \<not> committed x \<and> mayAvowAsFault x)"
  using assms by blast

lemma a_comparison_of_oneself_with_another_does_not_establish_commission_of_a_specifically_worse_act_without_a_bridge:
  fixes person :: "'e"
    and humblyJudgesSelfWorse believesWorseDeed mayReportWorseDeed :: "'e \<Rightarrow> bool"
  assumes "humblyJudgesSelfWorse person"
      "(\<forall> x. humblyJudgesSelfWorse x \<longrightarrow> believesWorseDeed x)"
      "(\<forall> x. believesWorseDeed x \<longrightarrow> mayReportWorseDeed x)"
  shows "mayReportWorseDeed person"
  using assms by blast

lemma prudential_disclosure_of_a_doubt_would_be_an_assertion_of_gravity_only_if_the_modes_of_speech_were_identical:
  fixes doubtfulDeed :: "'e"
    and discloseWhileDoubting assertAsMortal :: "'e \<Rightarrow> bool"
  assumes "discloseWhileDoubting doubtfulDeed"
      "(\<forall> x. discloseWhileDoubting x \<longrightarrow> assertAsMortal x)"
  shows "assertAsMortal doubtfulDeed"
  using assms by blast

lemma the_inference_from_vicarious_satisfaction_needs_the_same_personal_reference_in_statement_and_payment:
  fixes alienFault :: "'e"
    and maySatisfyFor mayAvowAsOwn :: "'e \<Rightarrow> bool"
  assumes "maySatisfyFor alienFault"
      "(\<forall> x. maySatisfyFor x \<longrightarrow> mayAvowAsOwn x)"
  shows "mayAvowAsOwn alienFault"
  using assms by blast

lemma knowingly_avowing_an_uncommitted_act_would_conflict_with_truthful_confession:
  fixes statement :: "'e"
    and knowinglyFalse mayUtterInConfession :: "'e \<Rightarrow> bool"
  assumes "knowinglyFalse statement"
      "(\<forall> x. mayUtterInConfession x \<longrightarrow> \<not> knowinglyFalse x)"
  shows "\<not> mayUtterInConfession statement"
  using assms by blast

lemma an_accusation_unsupported_by_the_relevant_witness_fails_the_proposed_judicial_standard:
  fixes charge :: "'e"
    and conscienceAttests mayAccuse :: "'e \<Rightarrow> bool"
  assumes "\<not> conscienceAttests charge"
      "(\<forall> x. mayAccuse x \<longrightarrow> conscienceAttests x)"
  shows "\<not> mayAccuse charge"
  using assms by blast

lemma admitting_fear_about_the_motive_of_an_actual_deed_is_not_avowing_a_nonexistent_deed:
  fixes actual invented :: "'e"
    and committed fearsHiddenFault :: "'e \<Rightarrow> bool"
  assumes "committed actual"
      "fearsHiddenFault actual"
      "\<not> committed invented"
  shows "fearsHiddenFault actual \<and> actual \<noteq> invented"
  using assms by metis

lemma fear_of_pride_in_a_good_seeming_act_need_not_involve_judging_it_worse_in_kind:
  fixes act :: "'e"
    and fearsPride believesWorseInKind :: "'e \<Rightarrow> bool"
  assumes "fearsPride act"
      "\<not> believesWorseInKind act"
  shows "\<not> ((\<forall> x. fearsPride x \<longrightarrow> believesWorseInKind x))"
  using assms by blast

lemma truthful_disclosure_can_include_uncertainty_without_asserting_the_disputed_classification:
  fixes act :: "'e"
    and mustDisclose doubtsGravity mayAssertCertain :: "'e \<Rightarrow> bool"
  assumes "mustDisclose act"
      "doubtsGravity act"
      "(\<forall> x. doubtsGravity x \<longrightarrow> \<not> mayAssertCertain x)"
  shows "mustDisclose act \<and> \<not> mayAssertCertain act"
  using assms by blast

lemma a_sincere_mistake_fails_the_condition_of_speaking_against_ones_belief:
  fixes deed :: "'e"
    and occurred believesOccurred knowinglyMisreports :: "'e \<Rightarrow> bool"
  assumes "\<not> occurred deed"
      "believesOccurred deed"
      "(\<forall> x. knowinglyMisreports x \<longrightarrow> \<not> believesOccurred x)"
  shows "\<not> occurred deed \<and> \<not> knowinglyMisreports deed"
  using assms by blast

lemma hugh_of_saint_victors_warning_entails_immediacy_only_if_every_delay_without_necessity_is_contempt:
  fixes occasion :: "'e"
    and delayed outOfNecessity contemptuous :: "'e \<Rightarrow> bool"
  assumes "delayed occasion"
      "\<not> outOfNecessity occasion"
      "(\<forall> t. delayed t \<longrightarrow> \<not> outOfNecessity t \<longrightarrow> contemptuous t)"
  shows "contemptuous occasion"
  using assms by blast

lemma the_urgency_of_medical_care_transfers_only_if_the_comparison_case_is_itself_urgent:
  fixes caseOfIllness :: "'e"
    and bodilyRemedyUrgent spiritualRemedyUrgent :: "'e \<Rightarrow> bool"
  assumes "bodilyRemedyUrgent caseOfIllness"
      "(\<forall> x. bodilyRemedyUrgent x \<longrightarrow> spiritualRemedyUrgent x)"
  shows "spiritualRemedyUrgent caseOfIllness"
  using assms by blast

lemma an_unqualified_rule_for_undated_debts_would_make_an_affirmative_obligation_due_immediately:
  fixes confession :: "'e"
    and owedWithoutDate dueImmediately :: "'e \<Rightarrow> bool"
  assumes "owedWithoutDate confession"
      "(\<forall> d. owedWithoutDate d \<longrightarrow> dueImmediately d)"
  shows "dueImmediately confession"
  using assms by blast

lemma the_precept_fixing_an_occasion_does_not_by_itself_fix_every_earlier_occasion:
  fixes confessionDate communionDate earlier :: "nat"
  assumes "confessionDate = communionDate"
      "earlier < communionDate"
  shows "earlier < confessionDate"
  using assms by simp

lemma assigning_a_new_grave_omission_to_every_opportunity_multiplies_omissions_during_one_delay:
  fixes first second :: "'e"
    and opportunity :: "'e \<Rightarrow> bool"
    and omissionAt :: "'e \<Rightarrow> nat"
  assumes "opportunity first"
      "opportunity second"
      "first \<noteq> second"
      "(\<forall> x y. opportunity x \<longrightarrow> opportunity y \<longrightarrow> omissionAt x = omissionAt y \<longrightarrow> x = y)"
  shows "omissionAt first \<noteq> omissionAt second"
  using assms by blast

lemma a_statement_about_dying_without_the_sacrament_does_not_encompass_every_earlier_delay:
  fixes earlier :: "'e"
    and diesWithoutSacrament coveredByHugh :: "'e \<Rightarrow> bool"
  assumes "\<not> diesWithoutSacrament earlier"
      "(\<forall> x. coveredByHugh x \<longrightarrow> diesWithoutSacrament x)"
  shows "\<not> coveredByHugh earlier"
  using assms by blast

lemma availability_of_a_physician_is_distinct_from_present_necessity_of_intervention:
  fixes occasion :: "'e"
    and physicianAvailable treatmentUrgent immediateDuty :: "'e \<Rightarrow> bool"
  assumes "physicianAvailable occasion"
      "\<not> treatmentUrgent occasion"
      "(\<forall> x. immediateDuty x \<longrightarrow> treatmentUrgent x)"
  shows "physicianAvailable occasion \<and> \<not> immediateDuty occasion"
  using assms by blast

lemma a_binding_affirmative_precept_can_have_particular_occasions_for_performance:
  fixes ordinary :: "'e"
    and obligationInForce dueAtThisMoment :: "'e \<Rightarrow> bool"
  assumes "obligationInForce ordinary"
      "\<not> dueAtThisMoment ordinary"
  shows "\<not> ((\<forall> t. obligationInForce t \<longrightarrow> dueAtThisMoment t))"
  using assms by blast

lemma the_generalization_from_positive_law_ignores_a_distinction_of_legislative_source:
  fixes confession :: "'e"
    and positiveLaw dispensableByPrelate :: "'e \<Rightarrow> bool"
  assumes "positiveLaw confession"
      "(\<forall> x. positiveLaw x \<longrightarrow> dispensableByPrelate x)"
  shows "dispensableByPrelate confession"
  using assms by blast

lemma the_argument_from_james_requires_identifying_an_apostolic_promulgator_with_the_instituting_author:
  fixes confession :: "'e"
    and apostolicallyPromulgated humanlyInstituted admitsHumanDispensation :: "'e \<Rightarrow> bool"
  assumes "apostolicallyPromulgated confession"
      "(\<forall> x. apostolicallyPromulgated x \<longrightarrow> humanlyInstituted x)"
      "(\<forall> x. humanlyInstituted x \<longrightarrow> admitsHumanDispensation x)"
  shows "admitsHumanDispensation confession"
  using assms by blast

lemma the_parallel_with_baptism_uses_the_necessity_of_a_sacrament_as_a_limit_on_dispensing_power:
  fixes baptism confession :: "'e"
    and indispensableSacramentalOrder dispensable :: "'e \<Rightarrow> bool"
  assumes "indispensableSacramentalOrder baptism"
      "indispensableSacramentalOrder confession"
      "(\<forall> x. indispensableSacramentalOrder x \<longrightarrow> \<not> dispensable x)"
  shows "\<not> dispensable baptism \<and> \<not> dispensable confession"
  using assms by blast

lemma positive_divine_law_can_share_the_binding_force_attributed_to_natural_law:
  fixes prescription :: "'e"
    and divinePositive beyondEcclesialDispensation :: "'e \<Rightarrow> bool"
  assumes "divinePositive prescription"
      "(\<forall> x. divinePositive x \<longrightarrow> beyondEcclesialDispensation x)"
  shows "(\<exists> x. divinePositive x \<and> beyondEcclesialDispensation x)"
  using assms by blast

lemma human_promulgation_and_divine_institution_can_belong_to_one_precept:
  fixes precept :: "'e"
    and promulgatedByJames divinelyInstituted firstInstitutedByJames :: "'e \<Rightarrow> bool"
  assumes "promulgatedByJames precept"
      "divinelyInstituted precept"
      "(\<forall> x. divinelyInstituted x \<longrightarrow> \<not> firstInstitutedByJames x)"
  shows "promulgatedByJames precept \<and> \<not> firstInstitutedByJames precept"
  using assms by blast

end
