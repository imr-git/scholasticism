theory The_Timing_Of_Baptism_And_The_Dispositions_Of_Adult_Candidates
  imports The_Obligation_To_Seek_Baptism_And_The_Absence_Of_Its_Outward_Act
begin

lemma leos_two_prescribed_seasons_would_require_every_candidate_to_wait_if_no_obligation_overrode_the_ordinary_calendar:
  fixes today easter pentecost :: "'d"
    and allowed :: "'d \<Rightarrow> bool"
  assumes "\<forall> d. allowed d \<longrightarrow> d = easter \<or> d = pentecost"
    "today \<noteq> easter \<and> today \<noteq> pentecost"
  shows "\<not> allowed today"
  using assms by blast

lemma the_emergency_exception_to_leos_two_seasons_is_compatible_with_the_calendar_for_ordinary_administration:
  fixes today easter pentecost :: "'d"
    and mayBaptizeNow :: "'d \<Rightarrow> bool"
  assumes "today \<noteq> easter \<and> today \<noteq> pentecost"
    "mayBaptizeNow today"
  shows "\<not> (\<forall> d. mayBaptizeNow d \<longrightarrow> d = easter \<or> d = pentecost)"
  using assms by blast

lemma a_waiting_period_for_a_specific_group_of_candidates_does_not_on_its_own_fix_a_period_for_every_candidate:
  fixes covered waits :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. covered p \<longrightarrow> waits p"
    "\<forall> p. covered p"
  shows "\<forall> p. waits p"
  using assms by blast

lemma the_councils_own_exception_for_serious_illness_limits_the_waiting_rule_cited_in_the_objection:
  fixes candidate :: "'p"
    and covered ill mustWait :: "'p \<Rightarrow> bool"
  assumes "covered candidate \<and> ill candidate"
    "\<forall> p. ill p \<longrightarrow> \<not> mustWait p"
  shows "\<not> (\<forall> p. covered p \<longrightarrow> mustWait p)"
  using assms by blast

lemma counting_only_the_faults_already_committed_would_make_later_baptism_seem_preferable:
  fixes early late :: "'t"
    and clearsMore ranksAbove :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "clearsMore late early"
    "\<forall> x y. clearsMore x y \<longrightarrow> ranksAbove x y"
  shows "ranksAbove late early"
  using assms by blast

lemma the_prevention_of_a_future_fault_is_a_good_that_a_count_of_forgiven_past_faults_omits:
  fixes early late :: "'t"
    and preventsPossibleFault :: "'t \<Rightarrow> bool"
    and countsAsAdvantage :: "'t \<Rightarrow> bool"
  assumes "preventsPossibleFault early"
    "\<not> preventsPossibleFault late"
    "\<forall> t. preventsPossibleFault t \<longrightarrow> countsAsAdvantage t"
  shows "countsAsAdvantage early \<and> early \<noteq> late"
  using assms by blast

lemma the_sirach_warning_agrees_with_the_absence_of_a_reason_to_wait_for_instruction_in_an_infant:
  fixes infant :: "'p"
    and waitForInstruction gainsInstruction :: "'p \<Rightarrow> bool"
  assumes "\<not> gainsInstruction infant"
    "\<forall> p. waitForInstruction p \<longrightarrow> gainsInstruction p"
  shows "\<not> waitForInstruction infant"
  by (rule a_reason_to_wait_for_instruction_depends_on_the_capacity_to_gain_it[where infant=infant and delayForInstruction=waitForInstruction and gainsInstructionByWaiting=gainsInstruction, OF assms(1,2)])

lemma zechariahs_open_fountain_gives_a_remedy_for_sinners_but_does_not_specify_their_present_attitude_in_the_description:
  fixes persistent :: "'p"
    and hasPastFault admitted :: "'p \<Rightarrow> bool"
  assumes "hasPastFault persistent"
    "\<forall> p. hasPastFault p \<longrightarrow> admitted p"
  shows "admitted persistent"
  using assms by blast

lemma the_prophecy_applies_to_the_penitent_sinner_without_entailing_the_admission_of_someone_resolved_to_persist:
  fixes penitent persistent :: "'p"
    and pastFault renounces firmInFault admitted :: "'p \<Rightarrow> bool"
  assumes "pastFault penitent \<and> renounces penitent"
    "firmInFault persistent"
    "\<forall> p. pastFault p \<longrightarrow> renounces p \<longrightarrow> admitted p"
    "\<forall> p. firmInFault p \<longrightarrow> \<not> admitted p"
  shows "admitted penitent \<and> \<not> admitted persistent"
  by (rule past_fault_and_a_present_resolution_to_persist_affect_reception_differently[where penitent=penitent and persistent=persistent and pastFault=pastFault and renouncesFault=renounces and firmInFault=firmInFault and admitted=admitted, OF assms(1-4)])

lemma the_physicians_coming_for_the_sick_would_imply_immediate_outward_administration_if_need_alone_fixed_its_time:
  fixes candidate :: "'p"
    and needsHealing immediatelyPrepared :: "'p \<Rightarrow> bool"
  assumes "needsHealing candidate"
    "\<forall> p. needsHealing p \<longrightarrow> immediatelyPrepared p"
  shows "immediatelyPrepared candidate"
  using assms by blast

lemma the_inward_action_attributed_to_christ_can_precede_the_visible_sign_on_which_a_human_minister_relies:
  fixes candidate :: "'p"
    and inwardlyPrepared visibleSign authorizedNow :: "'p \<Rightarrow> bool"
  assumes "inwardlyPrepared candidate \<and> \<not> visibleSign candidate"
    "\<forall> p. authorizedNow p \<longrightarrow> visibleSign p"
  shows "inwardlyPrepared candidate \<and> \<not> authorizedNow candidate"
  using assms by blast

lemma calling_the_character_an_aid_yields_immediate_admission_only_if_every_possible_aid_must_be_given_under_every_disposition:
  fixes candidate :: "'p"
    and wouldReceiveAid shouldAdmit :: "'p \<Rightarrow> bool"
  assumes "wouldReceiveAid candidate"
    "\<forall> p. wouldReceiveAid p \<longrightarrow> shouldAdmit p"
  shows "shouldAdmit candidate"
  using assms by blast

lemma a_present_will_to_persist_in_fault_conflicts_with_the_charity_by_which_faith_is_formed:
  fixes candidate :: "'p"
    and hasFaith charity fixedWill receivesSavingEffect :: "'p \<Rightarrow> bool"
  assumes "hasFaith candidate"
    "fixedWill candidate"
    "\<forall> p. fixedWill p \<longrightarrow> \<not> charity p"
    "\<forall> p. receivesSavingEffect p \<longrightarrow> charity p"
  shows "hasFaith candidate \<and> \<not> receivesSavingEffect candidate"
  using assms by blast

lemma augustines_distinction_of_creation_and_justification_requires_the_adult_wills_cooperation_in_the_saving_effect:
  fixes candidate :: "'p"
    and cooperates justified :: "'p \<Rightarrow> bool"
  assumes "\<not> cooperates candidate"
    "\<forall> p. justified p \<longrightarrow> cooperates p"
  shows "\<not> justified candidate"
  using assms by blast

lemma that_each_fault_receives_a_just_response_does_not_assign_an_additional_penal_work_to_the_recipient_without_a_rule_about_the_bearer:
  fixes recipient :: "'p"
    and faultPersonallyIncurred paysByOwnPenalty :: "'p \<Rightarrow> bool"
  assumes "faultPersonallyIncurred recipient"
    "\<forall> p. faultPersonallyIncurred p \<longrightarrow> paysByOwnPenalty p"
  shows "paysByOwnPenalty recipient"
  using assms by blast

lemma membership_in_christ_supplies_the_relation_by_which_his_satisfaction_is_applied_to_the_recipient:
  fixes candidate :: "'p"
    and sharesSatisfaction discharged owesFurther :: "'p \<Rightarrow> bool"
  assumes "sharesSatisfaction candidate"
    "\<forall> p. sharesSatisfaction p \<longrightarrow> discharged p"
    "\<forall> p. discharged p \<longrightarrow> \<not> owesFurther p"
  shows "\<not> owesFurther candidate"
  by (rule sufficient_satisfaction_through_christ_excludes_an_additional_penalty_as_a_price_of_baptism[where candidate=candidate and participatesInSatisfaction=sharesSatisfaction and debtDischarged=discharged and owesFurtherSatisfaction=owesFurther, OF assms(1-3)])

lemma the_usefulness_of_penal_exercises_for_formation_does_not_imply_that_every_new_convert_ought_to_receive_them:
  fixes candidate :: "'p"
    and needsFormation mustReceivePenalty :: "'p \<Rightarrow> bool"
  assumes "needsFormation candidate"
    "\<forall> p. needsFormation p \<longrightarrow> mustReceivePenalty p"
  shows "mustReceivePenalty candidate"
  using assms by blast

lemma a_beginner_can_receive_exercise_in_justice_without_an_imposed_penal_work:
  fixes gentle :: "'w"
    and formsInJustice penal :: "'w \<Rightarrow> bool"
  assumes "formsInJustice gentle \<and> \<not> penal gentle"
  shows "\<not> (\<forall> w. formsInJustice w \<longrightarrow> penal w)"
  using assms by blast

lemma an_obligation_to_restore_a_neighbors_property_implies_a_new_penalty_to_god_only_if_the_two_requirements_are_of_one_kind:
  fixes candidate :: "'p"
    and owesRestitution owesPastPenalty :: "'p \<Rightarrow> bool"
  assumes "owesRestitution candidate"
    "\<forall> p. owesRestitution p \<longrightarrow> owesPastPenalty p"
  shows "owesPastPenalty candidate"
  using assms by blast

lemma the_obligation_to_end_an_ongoing_injustice_can_remain_after_the_penalty_for_past_sins_is_discharged:
  fixes recipient :: "'p"
    and retainsAnothers owesRestitution owesPastPenalty :: "'p \<Rightarrow> bool"
  assumes "retainsAnothers recipient"
    "\<forall> p. retainsAnothers p \<longrightarrow> owesRestitution p"
    "\<not> owesPastPenalty recipient"
  shows "owesRestitution recipient \<and> \<not> (\<forall> p. owesRestitution p \<longrightarrow> owesPastPenalty p)"
  using assms by blast

lemma release_from_an_outstanding_debt_is_a_further_baptismal_benefit_even_when_guilt_was_already_remitted:
  fixes before after :: "'t"
    and remitted owesSatisfaction :: "'t \<Rightarrow> bool"
  assumes "remitted before"
    "owesSatisfaction before"
    "\<not> owesSatisfaction after"
  shows "remitted before \<and> before \<noteq> after"
  by (rule new_baptismal_benefits_are_possible_for_one_whose_guilt_was_already_remitted[where before=before and after=after and remitted=remitted and owesSatisfaction=owesSatisfaction, OF assms(1-3)])

lemma the_confessions_reported_at_johns_baptism_establish_the_same_requirement_at_christs_only_if_every_preparatory_feature_carries_over:
  fixes john christ :: "'r"
    and confessionRequired :: "'r \<Rightarrow> bool"
    and morePerfect :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "confessionRequired john"
    "morePerfect christ john"
    "\<forall> r s. morePerfect r s \<longrightarrow> confessionRequired s \<longrightarrow> confessionRequired r"
  shows "confessionRequired christ"
  using assms by blast

lemma the_different_relation_of_johns_washing_to_remission_explains_the_different_role_of_an_external_confession:
  fixes john christ :: "'r"
    and usesConfessionToSetPenance imposesPenalty :: "'r \<Rightarrow> bool"
  assumes "usesConfessionToSetPenance john"
    "\<forall> r. usesConfessionToSetPenance r \<longrightarrow> imposesPenalty r"
    "\<not> imposesPenalty christ"
  shows "imposesPenalty john \<and> \<not> usesConfessionToSetPenance christ"
  using assms by blast

lemma the_proverb_about_acknowledging_faults_requires_special_external_confession_only_if_all_acknowledgment_has_that_form:
  fixes receivesMercy acknowledges makesParticularConfession :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. receivesMercy p \<longrightarrow> acknowledges p"
    "\<forall> p. acknowledges p \<longrightarrow> makesParticularConfession p"
  shows "\<forall> p. receivesMercy p \<longrightarrow> makesParticularConfession p"
  using assms by blast

lemma inward_acknowledgment_and_the_general_renunciation_can_meet_the_stated_condition_without_an_itemized_confession:
  fixes recipient :: "'p"
    and inward generalRenunciation particular meetsCondition :: "'p \<Rightarrow> bool"
  assumes "inward recipient \<and> generalRenunciation recipient \<and> \<not> particular recipient"
    "\<forall> p. inward p \<longrightarrow> generalRenunciation p \<longrightarrow> meetsCondition p"
  shows "meetsCondition recipient \<and> \<not> (\<forall> p. meetsCondition p \<longrightarrow> particular p)"
  using assms by blast

lemma a_part_of_the_sacrament_of_penance_would_be_required_before_baptism_if_the_required_inward_penance_had_to_be_that_sacrament:
  fixes inwardPenance sacramentalPenance confession :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. inwardPenance p \<longrightarrow> sacramentalPenance p"
    "\<forall> p. sacramentalPenance p \<longrightarrow> confession p"
  shows "\<forall> p. inwardPenance p \<longrightarrow> confession p"
  using assms by blast

lemma the_inward_virtue_required_for_baptism_is_distinct_from_the_particular_act_of_confession_belonging_to_sacramental_penance:
  fixes candidate :: "'p"
    and interiorRepentance externalConfession prepared :: "'p \<Rightarrow> bool"
  assumes "interiorRepentance candidate"
    "\<not> externalConfession candidate"
    "\<forall> p. interiorRepentance p \<longrightarrow> prepared p"
  shows "prepared candidate \<and> \<not> externalConfession candidate"
  by (rule interior_acknowledgment_and_external_sacramental_confession_are_distinct_requirements[where candidate=candidate and interiorRepentance=interiorRepentance and externalConfession=externalConfession and requiredBefore=prepared, OF assms(1-3)])

lemma the_exemption_from_the_external_lament_of_penitential_confession_excludes_a_universal_requirement_of_that_kind_of_confession:
  fixes candidate :: "'p"
    and imposedConfession imposedLament :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. imposedConfession p \<longrightarrow> imposedLament p"
    "\<not> imposedLament candidate"
  shows "\<not> imposedConfession candidate"
  using assms by blast

end
