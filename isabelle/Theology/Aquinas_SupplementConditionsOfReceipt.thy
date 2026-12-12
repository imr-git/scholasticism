theory Aquinas_SupplementConditionsOfReceipt
  imports Aquinas_SupplementCommonAndParticularGoods
begin

lemma the_possible_use_of_merits_to_obtain_grace_does_not_alone_determine_the_intention_of_the_present_distribution:
  fixes work :: "'e"
    and canMeritGrace assignedForGrace :: "'e \<Rightarrow> bool"
  assumes "canMeritGrace work"
      "\<not> assignedForGrace work"
  shows "\<not> ((\<forall> x. canMeritGrace x \<longrightarrow> assignedForGrace x))"
  using assms by blast

lemma greater_need_transfers_to_greater_receipt_only_under_a_monotonicity_rule_for_this_particular_grant:
  fixes reconciled unreconciled :: "'e"
    and need :: "'e \<Rightarrow> nat"
    and mayReceive :: "'e \<Rightarrow> bool"
  assumes "need reconciled < need unreconciled"
      "mayReceive reconciled"
      "(\<forall> x y. need x < need y \<longrightarrow> mayReceive x \<longrightarrow> mayReceive y)"
  shows "mayReceive unreconciled"
  using assms by blast

lemma a_mortal_fault_that_breaks_living_union_precludes_the_specific_effect_requiring_such_union:
  fixes person :: "'e"
    and mortal livingUnion receivesGrant :: "'e \<Rightarrow> bool"
  assumes "mortal person"
      "(\<forall> x. mortal x \<longrightarrow> \<not> livingUnion x)"
      "(\<forall> x. receivesGrant x \<longrightarrow> livingUnion x)"
  shows "\<not> receivesGrant person"
  using assms unremitted_mortal_guilt_precludes_the_specified_remission_of_penalty by metis

lemma ordering_by_need_can_reverse_the_ordering_by_capacity_to_receive:
  fixes reconciled unreconciled :: "'e"
    and need capacity :: "'e \<Rightarrow> nat"
  assumes "need reconciled < need unreconciled"
      "capacity unreconciled < capacity reconciled"
  shows "\<not> ((\<forall> x y. need x < need y \<longrightarrow> capacity x \<le> capacity y))"
  using assms by fastforce

lemma those_who_supply_others_would_be_ineligible_only_if_giving_and_needing_were_incompatible_across_every_time_and_respect:
  fixes religious :: "'e"
    and suppliesOthers mayNeedSupplement :: "'e \<Rightarrow> bool"
  assumes "suppliesOthers religious"
      "(\<forall> x. suppliesOthers x \<longrightarrow> \<not> mayNeedSupplement x)"
  shows "\<not> mayNeedSupplement religious"
  using assms by blast

lemma a_risk_to_regular_observance_would_exclude_the_benefit_only_if_eligibility_itself_entailed_dissolution:
  fixes religious :: "'e"
    and eligible necessarilyDisruptsRule :: "'e \<Rightarrow> bool"
  assumes "\<not> necessarilyDisruptsRule religious"
      "(\<forall> x. eligible x \<longrightarrow> necessarilyDisruptsRule x)"
  shows "\<not> eligible religious"
  using assms by blast

lemma a_good_state_cannot_itself_be_the_ground_of_an_alleged_loss_under_the_contrarys_rule:
  fixes religiousLife :: "'e"
    and good causesLossAsSuch :: "'e \<Rightarrow> bool"
  assumes "good religiousLife"
      "(\<forall> x. good x \<longrightarrow> \<not> causesLossAsSuch x)"
  shows "\<not> causesLossAsSuch religiousLife"
  using assms by blast

lemma a_surplus_at_one_time_is_consistent_with_a_debt_at_a_later_time:
  fixes earlier laterTime :: "nat"
    and surplus debt :: "nat \<Rightarrow> bool"
  assumes "surplus earlier"
      "debt laterTime"
      "earlier < laterTime"
  shows "(\<exists> t u. t \<noteq> u \<and> surplus t \<and> debt u)"
  using assms by (metis less_irrefl)

lemma a_penitential_grant_need_not_release_a_distinct_disciplinary_penalty_imposed_in_chapter:
  fixes chapterPenalty penitentialPenalty :: "'e"
    and dischargedByGrant :: "'e \<Rightarrow> bool"
  assumes "dischargedByGrant penitentialPenalty"
      "\<not> dischargedByGrant chapterPenalty"
  shows "chapterPenalty \<noteq> penitentialPenalty"
  using assms by metis

lemma willing_an_act_one_cannot_perform_yields_the_conditioned_grant_only_if_will_counts_as_performance_for_this_reward:
  fixes poor :: "'e"
    and alms :: "'f"
    and wills performs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and receives :: "'e \<Rightarrow> bool"
  assumes "wills poor alms"
      "(\<forall> x y. wills x y \<longrightarrow> performs x y)"
      "(\<forall> x. performs x alms \<longrightarrow> receives x)"
  shows "receives poor"
  using assms by blast

lemma the_transferability_of_ones_own_work_entails_transferability_of_a_grant_only_if_the_recipient_controls_both_intentions:
  fixes donor neighbor :: "'e"
    and canApplyOwnWork canRedirectGrant :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "canApplyOwnWork donor neighbor"
      "(\<forall> x y. canApplyOwnWork x y \<longrightarrow> canRedirectGrant x y)"
  shows "canRedirectGrant donor neighbor"
  using assms by blast

lemma failure_of_the_specified_act_blocks_a_grant_conditioned_on_that_very_act:
  fixes recipient :: "'e"
    and requiredWork :: "'f"
    and performs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and receives :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. receives x \<longrightarrow> performs x requiredWork)"
      "\<not> performs recipient requiredWork"
  shows "\<not> receives recipient"
  using assms nonperformance_defeats_a_conditioned_grant by metis

lemma willingness_can_count_for_essential_reward_without_meeting_a_separate_performance_condition:
  fixes person :: "'e"
    and willing earnsEssential actuallyPerforms receivesSpecific :: "'e \<Rightarrow> bool"
  assumes "willing person"
      "(\<forall> x. willing x \<longrightarrow> earnsEssential x)"
      "\<not> actuallyPerforms person"
      "(\<forall> x. receivesSpecific x \<longrightarrow> actuallyPerforms x)"
  shows "earnsEssential person \<and> \<not> receivesSpecific person"
  using assms by blast

lemma an_explicit_beneficiary_clause_can_extend_the_distribution_to_the_named_other_person:
  fixes worker neighbor :: "'e"
    and performsFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and coveredByTerms receives :: "'e \<Rightarrow> bool"
  assumes "performsFor worker neighbor"
      "(\<forall> x y. performsFor x y \<longrightarrow> coveredByTerms y)"
      "(\<forall> y. coveredByTerms y \<longrightarrow> receives y)"
  shows "receives neighbor"
  using assms by blast

lemma a_ban_on_self_jurisdiction_would_exclude_receipt_only_if_receiving_a_general_grant_were_a_judgment_on_oneself:
  fixes prelate :: "'e"
    and exercisesSelfJurisdiction receivesGeneralGrant :: "'e \<Rightarrow> bool"
  assumes "\<not> exercisesSelfJurisdiction prelate"
      "(\<forall> x. receivesGeneralGrant x \<longrightarrow> exercisesSelfJurisdiction x)"
  shows "\<not> receivesGeneralGrant prelate"
  using assms by blast

lemma the_personal_impunity_objection_requires_an_undirected_power_to_make_ones_own_benefit_the_sole_reason_for_a_grant:
  fixes prelate :: "'e"
    and eligibleUnderGeneralGrant canGrantForSelfAlone :: "'e \<Rightarrow> bool"
  assumes "eligibleUnderGeneralGrant prelate"
      "(\<forall> x. eligibleUnderGeneralGrant x \<longrightarrow> canGrantForSelfAlone x)"
  shows "canGrantForSelfAlone prelate"
  using assms by blast

lemma the_inability_to_excommunicate_oneself_reaches_indulgences_only_if_distribution_is_a_sentence:
  fixes prelate :: "'e"
    and canPassSelfSentence canReceiveOwnGeneralGrant :: "'e \<Rightarrow> bool"
  assumes "\<not> canPassSelfSentence prelate"
      "(\<forall> x. canReceiveOwnGeneralGrant x \<longrightarrow> canPassSelfSentence x)"
  shows "\<not> canReceiveOwnGeneralGrant prelate"
  using assms by blast

lemma exclusion_only_by_reason_of_being_the_distributor_would_deny_one_otherwise_qualifying_participant:
  fixes prelate other :: "'e"
    and qualifies receives :: "'e \<Rightarrow> bool"
  assumes "qualifies prelate \<and> qualifies other"
      "receives other"
      "\<not> receives prelate"
  shows "(qualifies other \<and> receives other) \<and> \<not> ((\<forall> x. qualifies x \<longrightarrow> receives x))"
  using assms by blast

lemma benefiting_from_a_general_allocation_does_not_require_a_personally_directed_exercise_of_jurisdiction:
  fixes prelate :: "'e"
    and included meetsConditions receives solePersonalInducement :: "'e \<Rightarrow> bool"
  assumes "included prelate"
      "meetsConditions prelate"
      "(\<forall> x. included x \<longrightarrow> meetsConditions x \<longrightarrow> receives x)"
      "\<not> solePersonalInducement prelate"
  shows "receives prelate \<and> \<not> solePersonalInducement prelate"
  using assms a_prelate_can_share_a_general_grant_without_being_its_sole_inducement by metis

lemma a_general_distribution_can_include_its_agent_without_making_that_agent_judge_and_accused_in_one_case:
  fixes prelate :: "'e"
    and underGeneralDistribution canJudgeOwnCase :: "'e \<Rightarrow> bool"
  assumes "underGeneralDistribution prelate"
      "\<not> canJudgeOwnCase prelate"
  shows "\<not> ((\<forall> x. underGeneralDistribution x \<longrightarrow> canJudgeOwnCase x))"
  using assms by blast

end
