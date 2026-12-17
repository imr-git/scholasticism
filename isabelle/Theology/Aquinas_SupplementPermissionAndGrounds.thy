theory Aquinas_SupplementPermissionAndGrounds
  imports Aquinas_SupplementEnduringCareAndException
begin

lemma failure_to_prohibit_is_not_equivalent_to_approval_when_the_legislator_can_reasonably_foresee_a_graver_wrong_from_a_prohibition:
  fixes lawgiver :: "'e"
    and failsToProhibit endorses :: "'e \<Rightarrow> bool"
  assumes "failsToProhibit lawgiver \<and> \<not> endorses lawgiver"
  shows "\<not> ((\<forall> x. failsToProhibit x \<longrightarrow> endorses x))"
  using assms by blast

lemma a_prophetic_imperative_can_establish_a_binding_command_only_if_its_intended_force_is_so_read:
  fixes verse :: "'e"
    and imperativeForm prescriptiveForce :: "'e \<Rightarrow> bool"
  assumes "imperativeForm verse"
      "\<not> prescriptiveForce verse"
  shows "\<not> ((\<forall> x. imperativeForm x \<longrightarrow> prescriptiveForce x))"
  using assms by blast

lemma a_common_reason_for_two_permissions_does_not_require_identical_moral_status_of_both_permitted_acts:
  fixes remarriage repudiation :: "'e"
    and avoidsWorse :: "'e \<Rightarrow> bool"
    and approvalStatus :: "'e \<Rightarrow> nat"
  assumes "avoidsWorse remarriage \<and> avoidsWorse repudiation"
      "approvalStatus remarriage \<noteq> approvalStatus repudiation"
  shows "\<not> ((\<forall> x y. avoidsWorse x \<longrightarrow> avoidsWorse y \<longrightarrow> approvalStatus x = approvalStatus y))"
  using assms by blast

lemma a_condition_that_occasions_a_permission_is_distinct_from_the_authority_that_might_excuse_the_act:
  fixes hardness permission :: "'e"
    and canExcuse :: "'e \<Rightarrow> bool"
  assumes "\<not> canExcuse hardness"
      "canExcuse permission"
  shows "hardness \<noteq> permission"
  using assms by auto

lemma tolerating_an_act_under_a_statute_does_not_itself_show_that_the_legislator_proposed_it_as_a_pattern_of_justice:
  fixes act :: "'e"
    and statutorilyTolerated exampleOfJustice :: "'e \<Rightarrow> bool"
  assumes "statutorilyTolerated act \<and> \<not> exampleOfJustice act"
  shows "\<not> ((\<forall> x. statutorilyTolerated x \<longrightarrow> exampleOfJustice x))"
  using assms by blast

datatype interpretation_of_writ = ExternalPenaltyOnly | DivinePermissionRemovesGuilt
fun blame_under_writ :: "interpretation_of_writ \<Rightarrow> bool \<times> bool" where
 "blame_under_writ ExternalPenaltyOnly = (True, False)" |
 "blame_under_writ DivinePermissionRemovesGuilt = (False, False)"
lemma the_two_readings_share_the_absence_of_an_external_penalty_but_differ_on_whether_divine_permission_removes_guilt:
 "(\<forall>r. \<not> snd (blame_under_writ r)) \<and> fst (blame_under_writ ExternalPenaltyOnly) \<noteq> fst (blame_under_writ DivinePermissionRemovesGuilt)"
 by (simp; metis interpretation_of_writ.exhaust blame_under_writ.simps snd_conv)

lemma the_sources_tolerance_argument_needs_both_a_lack_of_expected_correction_and_a_graver_alternative:
  fixes prohibition :: "'e"
    and likelyToCorrect risksWorse qualifiedTolerance :: "'e \<Rightarrow> bool"
  assumes "\<not> likelyToCorrect prohibition"
      "risksWorse prohibition"
      "(\<forall> x. \<not> likelyToCorrect x \<longrightarrow> risksWorse x \<longrightarrow> qualifiedTolerance x)"
  shows "qualifiedTolerance prohibition"
  using assms by blast

lemma inspired_speech_and_permissive_force_are_compatible_in_the_reading_applied_to_malachi:
  fixes verse :: "'e"
    and inspired commandsRepudiation :: "'e \<Rightarrow> bool"
  assumes "inspired verse \<and> \<not> commandsRepudiation verse"
  shows "\<not> ((\<forall> x. inspired x \<longrightarrow> commandsRepudiation x))"
  using assms by blast

lemma sharing_a_protective_purpose_is_weaker_than_sharing_every_feature_of_a_permission:
  fixes one other :: "'e"
    and protective qualifiesAsApproved :: "'e \<Rightarrow> bool"
  assumes "protective one \<and> protective other"
      "qualifiesAsApproved one \<and> \<not> qualifiesAsApproved other"
  shows "(protective one \<and> protective other) \<and> one \<noteq> other"
  using assms by auto

lemma a_special_permission_due_to_a_disabling_condition_can_differ_from_an_excuse_based_on_the_condition_alone:
  fixes beneficiary :: "'e"
    and conditionAloneExcuses permissionExcuses :: "'e \<Rightarrow> bool"
  assumes "\<not> conditionAloneExcuses beneficiary \<and> permissionExcuses beneficiary"
  shows "\<not> ((\<forall> x. permissionExcuses x \<longrightarrow> conditionAloneExcuses x))"
  using assms by blast

lemma the_absence_of_liability_on_the_second_reading_does_not_add_the_positive_honor_of_pursuing_a_greater_good:
  fixes first second :: "'e"
    and noLiability positiveHonor :: "'e \<Rightarrow> bool"
  assumes "positiveHonor first"
      "noLiability second \<and> \<not> positiveHonor second"
  shows "\<not> ((\<forall> x. noLiability x \<longrightarrow> positiveHonor x)) \<and> positiveHonor first"
  using assms by blast

end
