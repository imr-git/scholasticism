theory Aquinas_SupplementMaritalSignAndOrders
  imports Aquinas_SupplementGravityAndNaming
begin

lemma two_spouses_living_at_different_times_can_be_distinct_members_of_a_history_without_being_contemporaries:
  fixes first second :: "'e"
    and earlier later :: "'e \<Rightarrow> bool"
  assumes "earlier first \<and> \<not> later first"
      "later second \<and> \<not> earlier second"
  shows "first \<noteq> second \<and> ((\<exists> x. earlier x)) \<and> ((\<exists> x. later x))"
  using assms by auto

lemma greater_intensity_of_desire_would_produce_the_same_irregularity_only_if_intensity_were_its_controlling_criterion:
  fixes successiveMarriages otherRelations :: "'e"
    and intensity :: "'e \<Rightarrow> nat"
    and irregular :: "'e \<Rightarrow> bool"
  assumes "intensity successiveMarriages < intensity otherRelations"
      "\<not> irregular otherRelations"
      "(\<forall> x y. intensity x < intensity y \<longrightarrow> irregular x \<longrightarrow> irregular y)"
  shows "\<not> irregular successiveMarriages"
  using assms by blast

lemma counterexamples_to_contract_alone_and_bodily_union_alone_leave_open_a_criterion_requiring_both:
  fixes contractOnly bodilyOnly :: "'e"
    and expressedConsent physicalUnion :: "'e \<Rightarrow> bool"
  assumes "expressedConsent contractOnly \<and> \<not> physicalUnion contractOnly"
      "physicalUnion bodilyOnly \<and> \<not> expressedConsent bodilyOnly"
  shows "\<not> (expressedConsent contractOnly \<and> physicalUnion contractOnly) \<and> \<not> (expressedConsent bodilyOnly \<and> physicalUnion bodilyOnly)"
  using assms by blast

lemma preservation_of_the_sacramental_essence_is_compatible_with_a_defect_of_comparative_signification_across_successive_unions:
  fixes subsequent :: "'e"
    and sacramentInItself fullySingleAcrossHistory :: "'e \<Rightarrow> bool"
  assumes "sacramentInItself subsequent \<and> \<not> fullySingleAcrossHistory subsequent"
  shows "\<not> ((\<forall> x. sacramentInItself x \<longrightarrow> fullySingleAcrossHistory x))"
  using assms by blast

lemma greater_reported_intensity_of_desire_does_not_imply_the_same_permanent_attachment_or_a_defect_of_sacramental_signification:
  fixes caseAtIssue :: "'e"
    and stronglySuggestsDesire persistentAttachment signDefect :: "'e \<Rightarrow> bool"
  assumes "stronglySuggestsDesire caseAtIssue \<and> \<not> persistentAttachment caseAtIssue \<and> \<not> signDefect caseAtIssue"
  shows "\<not> ((\<forall> x. stronglySuggestsDesire x \<longrightarrow> persistentAttachment x)) \<and> \<not> ((\<forall> x. stronglySuggestsDesire x \<longrightarrow> signDefect x))"
  using assms by blast

definition complete_union_sign_for_historical_irregularity :: "bool \<Rightarrow> bool \<Rightarrow> bool" where
 "complete_union_sign_for_historical_irregularity contract consummation \<longleftrightarrow> contract \<and> consummation"
lemma the_joint_sign_requires_both_consent_and_consummation_and_neither_feature_alone:
 "complete_union_sign_for_historical_irregularity contract consummation \<longleftrightarrow> contract \<and> consummation"
 by (simp add: complete_union_sign_for_historical_irregularity_def)

lemma the_absence_of_a_true_sacrament_in_one_union_excludes_a_defective_sign_only_if_resemblance_is_ruled_out:
  fixes attemptedUnion :: "'e"
    and trueSacrament recognizableSign :: "'e \<Rightarrow> bool"
  assumes "\<not> trueSacrament attemptedUnion"
      "(\<forall> x. recognizableSign x \<longrightarrow> trueSacrament x)"
  shows "\<not> recognizableSign attemptedUnion"
  using assms by blast

lemma the_same_moral_description_does_not_require_the_same_historical_irregularity_if_one_case_has_a_further_contractual_feature:
  fixes contracted withoutContract :: "'e"
    and morallyWrong hasContractualResemblance :: "'e \<Rightarrow> bool"
  assumes "morallyWrong contracted \<and> morallyWrong withoutContract"
      "hasContractualResemblance contracted \<and> \<not> hasContractualResemblance withoutContract"
  shows "(morallyWrong contracted \<and> morallyWrong withoutContract) \<and> contracted \<noteq> withoutContract"
  using assms by auto

lemma two_contracts_with_only_one_consummated_do_not_yet_supply_two_completed_unions_for_the_irregularity:
  fixes first second :: "'e"
    and contracted consummated :: "'e \<Rightarrow> bool"
  assumes "contracted first \<and> contracted second"
      "\<not> consummated first"
      "consummated second"
  shows "(contracted first \<and> contracted second) \<and> \<not> (consummated first \<and> consummated second) \<and> consummated second"
  using assms by blast

lemma a_resemblance_can_be_present_in_the_attempted_marriage_and_absent_in_another_nonmarital_case_although_neither_is_a_true_sacrament:
  fixes attempted other :: "'e"
    and trueSacrament resemblesSacrament :: "'e \<Rightarrow> bool"
  assumes "\<not> trueSacrament attempted \<and> resemblesSacrament attempted"
      "\<not> trueSacrament other \<and> \<not> resemblesSacrament other"
  shows "(\<not> trueSacrament attempted \<and> \<not> trueSacrament other) \<and> attempted \<noteq> other"
  using assms by auto

lemma completion_of_the_former_contract_changes_the_joint_sign_although_its_contract_was_already_present:
  fixes before after :: "bool"
  assumes "before = False"
      "after = True"
  shows "complete_union_sign_for_historical_irregularity True before = False \<and> complete_union_sign_for_historical_irregularity True after = True"
  using assms by (simp add: complete_union_sign_for_historical_irregularity_def)

end
