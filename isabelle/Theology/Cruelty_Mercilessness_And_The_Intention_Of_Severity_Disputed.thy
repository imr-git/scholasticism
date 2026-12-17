theory Cruelty_Mercilessness_And_The_Intention_Of_Severity_Disputed
  imports The_Daughters_Of_Anger_And_The_Omission_Of_A_Due_Response_Disputed
begin

lemma a_single_judgment_can_be_assessed_both_as_an_external_decision_and_as_an_exercise_of_restraint:
  fixes equitable due isJustice governsLetter restrains :: "'a \<Rightarrow> bool"
    and decision :: "'a"
  assumes "equitable decision"
    "\<forall> a. equitable a \<longrightarrow> due a"
    "\<forall> a. due a \<longrightarrow> isJustice a"
    "\<forall> a. equitable a \<longrightarrow> governsLetter a"
    "restrains decision"
  shows "(isJustice decision \<and> governsLetter decision) \<and> restrains decision"
  by (rule the_same_mitigation_can_follow_the_lawgivers_intention_and_express_the_judges_restraint[where equity=equitable and servesDue=due and isJustice=isJustice and governsLetter=governsLetter and restrains=restrains and mitigation=decision, OF assms])

lemma the_association_of_cruelty_with_lack_of_mercy_in_jeremiah_does_not_assign_a_unique_proper_opposite:
  fixes cruel merciless :: "'a \<Rightarrow> bool"
    and cited neglect :: "'a"
  assumes "cruel cited \<and> merciless cited"
    "merciless neglect \<and> \<not> cruel neglect"
  shows "(\<exists> a. cruel a \<and> merciless a) \<and> \<not> (\<forall> a. merciless a \<longrightarrow> cruel a)"
  using assms by blast

lemma casting_off_kin_supplies_an_objection_to_restricting_every_use_of_cruelty_to_an_excessive_penalty:
  fixes calledCruel withholdsAid imposesPenalty :: "'a \<Rightarrow> bool"
    and caseOfKin :: "'a"
  assumes "calledCruel caseOfKin"
    "withholdsAid caseOfKin"
    "\<not> imposesPenalty caseOfKin"
  shows "withholdsAid caseOfKin \<and> \<not> (\<forall> a. calledCruel a \<longrightarrow> imposesPenalty a)"
  using assms by blast

lemma senecas_hardness_in_exacting_penalties_conflicts_with_the_measure_required_by_clemency:
  fixes undue proportionate clement :: "'a \<Rightarrow> bool"
    and ruling :: "'a"
  assumes "undue ruling"
    "\<forall> a. undue a \<longrightarrow> \<not> proportionate a"
    "\<forall> a. clement a \<longrightarrow> proportionate a"
  shows "\<not> clement ruling"
  by (rule undue_severity_conflicts_with_the_moderation_of_clemency[where undueSeverity=undue and proportionate=proportionate and clement=clement and sanction=ruling, OF assms])

lemma the_excess_in_what_is_ruled_and_the_harsh_disposition_moving_the_ruler_can_have_different_fault_descriptions:
  fixes exceeds harsh unjust cruel :: "'a \<Rightarrow> bool"
    and ruling :: "'a"
  assumes "exceeds ruling"
    "harsh ruling"
    "\<forall> a. exceeds a \<longrightarrow> unjust a"
    "\<forall> a. harsh a \<longrightarrow> exceeds a \<longrightarrow> cruel a"
  shows "unjust ruling \<and> cruel ruling"
  using assms by blast

lemma a_benefit_given_and_an_excessive_burden_removed_can_both_relieve_a_neighbors_distress:
  fixes immediate :: "'v \<Rightarrow> 'o"
    and helps :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and mercy clem :: "'v"
    and relief :: "'e"
  assumes "immediate mercy \<noteq> immediate clem"
    "helps mercy relief \<and> helps clem relief"
  shows "\<exists> e. helps mercy e \<and> helps clem e \<and> mercy \<noteq> clem"
  by (rule meekness_and_clemency_can_contribute_to_a_common_outcome_by_different_routes[where proximateObject=immediate and contributesTo=helps and meekness=mercy and clemency=clem and outcome=relief, OF assms])

lemma aquinass_second_reading_of_withdrawal_treats_loss_of_an_expected_benefit_as_a_penalty:
  fixes withdrawn punitiveWithdrawal countedAsPenalty :: "'a \<Rightarrow> bool"
    and loss :: "'a"
  assumes "withdrawn loss"
    "punitiveWithdrawal loss"
    "\<forall> a. punitiveWithdrawal a \<longrightarrow> countedAsPenalty a"
  shows "\<exists> a. withdrawn a \<and> countedAsPenalty a"
  using assms by blast

lemma the_unique_opposite_argument_requires_both_candidates_to_be_properly_opposed_under_the_same_description:
  fixes properlyOpposed :: "'v \<Rightarrow> 'f \<Rightarrow> bool"
    and cruelty ferocity :: "'v"
    and clemency :: "'f"
  assumes "properlyOpposed cruelty clemency"
    "properlyOpposed ferocity clemency"
    "\<forall> v w f. properlyOpposed v f \<longrightarrow> properlyOpposed w f \<longrightarrow> v = w"
  shows "cruelty = ferocity"
  by (rule the_inference_from_a_common_opposite_requires_uniqueness_as_well_as_proper_opposition[where properlyOpposed=properlyOpposed and meek=cruelty and clem=ferocity and cruelty=clemency, OF assms])

lemma isidores_wordplay_about_severity_does_not_make_similarity_in_nonremission_an_identity_of_intention:
  fixes remits attendsJustice :: "'a \<Rightarrow> bool"
    and severe ferocious :: "'a"
  assumes "\<not> remits severe \<and> attendsJustice severe"
    "\<not> remits ferocious \<and> \<not> attendsJustice ferocious"
  shows "\<not> remits severe \<and> \<not> remits ferocious \<and> severe \<noteq> ferocious"
  using assms by metis

lemma gregorys_call_for_measured_zeal_presupposes_a_standard_against_which_excess_and_defect_are_compared:
  fixes usesMeasure :: "'a \<Rightarrow> bool"
    and cruel ferocious :: "'a"
  assumes "usesMeasure cruel"
    "\<not> usesMeasure ferocious"
  shows "cruel \<noteq> ferocious"
  using assms by metis

lemma senecas_case_of_disregarding_fault_differs_from_an_excessive_response_that_takes_fault_into_account:
  fixes considersFault excessive ignoresFault :: "'a \<Rightarrow> bool"
    and cruel ferocious :: "'a"
  assumes "considersFault cruel \<and> excessive cruel"
    "ignoresFault ferocious"
    "\<forall> a. ignoresFault a \<longrightarrow> \<not> considersFault a"
  shows "cruel \<noteq> ferocious"
  by (rule excessive_response_to_fault_and_delight_in_suffering_differ_in_their_object[where considersFault=considersFault and excessiveResponse=excessive and ignoresFault=ignoresFault and cruelty=cruel and ferocity=ferocious, OF assms])

lemma the_proposed_opposition_to_a_gift_of_piety_uses_the_theological_order_of_gifts:
  fixes filialBySpirit responsive gift :: "'a \<Rightarrow> bool"
    and piety :: "'a"
  assumes "filialBySpirit piety"
    "\<forall> a. filialBySpirit a \<longrightarrow> responsive a"
    "\<forall> a. responsive a \<longrightarrow> gift a"
  shows "gift piety"
  by (rule filial_reverence_moved_by_the_spirit_falls_under_the_account_of_a_gift[where filialReverenceBySpirit=filialBySpirit and responsiveToSpirit=responsive and exemplifiesGift=gift and worship=piety, OF assms])

lemma firmness_where_the_entire_penalty_remains_due_does_not_constitute_ferocity:
  fixes maintainsDue severe ignoresJustice :: "'a \<Rightarrow> bool"
    and ruling :: "'a"
  assumes "maintainsDue ruling"
    "severe ruling"
    "\<forall> a. maintainsDue a \<longrightarrow> \<not> ignoresJustice a"
  shows "\<not> (\<forall> a. severe a \<longrightarrow> ignoresJustice a)"
  using assms by blast

lemma an_omission_and_an_excess_can_be_opposites_on_the_scale_of_justice_whereas_disregard_for_that_scale_is_another_failure:
  fixes low due high :: "nat"
  assumes "low < due"
    "due < high"
  shows "low < high \<and> low \<noteq> due \<and> high \<noteq> due"
  using assms by auto

end
