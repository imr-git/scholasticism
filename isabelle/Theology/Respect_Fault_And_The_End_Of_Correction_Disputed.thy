theory Respect_Fault_And_The_End_Of_Correction_Disputed
  imports Correction_Office_And_Occasion_Disputed
begin

lemma the_mountain_and_ark_objection_requires_identifying_all_admonition_of_a_superior_with_the_forbidden_touch:
  fixes admonishesSuperior fallsUnderType forbidden :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "admonishesSuperior act"
    "\<forall> a. admonishesSuperior a \<longrightarrow> fallsUnderType a"
    "\<forall> a. fallsUnderType a \<longrightarrow> forbidden a"
  shows "forbidden act"
  using assms by blast

lemma the_glosss_description_of_paul_as_a_peer_would_exclude_a_subordinate_only_if_parity_were_required_for_every_kind_of_admonition:
  fixes equalOffice mayAdmonish :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and subordinate prelate :: "'p"
  assumes "\<not> equalOffice subordinate prelate"
    "\<forall> p q. mayAdmonish p q \<longrightarrow> equalOffice p q"
  shows "\<not> mayAdmonish subordinate prelate"
  using assms by blast

lemma gregorys_warning_rules_out_correction_if_it_entails_an_unqualified_claim_to_personal_superiority:
  fixes claimsSuperior mayCorrect :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and subordinate prelate :: "'p"
  assumes "\<not> claimsSuperior subordinate prelate"
    "\<forall> p q. mayCorrect p q \<longrightarrow> claimsSuperior p q"
  shows "\<not> mayCorrect subordinate prelate"
  using assms by blast

lemma augustines_call_for_mercy_toward_a_superior_in_danger_encompasses_a_fitting_fraternal_help:
  fixes danger properOccasionToHelp owedMercy :: "'p \<Rightarrow> bool"
    and prelate :: "'p"
  assumes "danger prelate"
    "\<forall> p. danger p \<longrightarrow> owedMercy p"
    "\<forall> p. owedMercy p \<longrightarrow> properOccasionToHelp p"
  shows "properOccasionToHelp prelate"
  using assms by blast

lemma the_typological_reading_restricts_the_prohibited_touch_to_irreverence_or_detraction:
  fixes respectful irreverent withinProhibitedType :: "'a \<Rightarrow> bool"
    and appeal :: "'a"
  assumes "respectful appeal"
    "\<forall> a. respectful a \<longrightarrow> \<not> irreverent a"
    "\<forall> a. withinProhibitedType a \<longrightarrow> irreverent a"
  shows "\<not> withinProhibitedType appeal"
  using assms by blast

lemma someone_without_equal_office_can_make_the_respectful_appeal_illustrated_by_archippus:
  fixes under actsForGood respectful mayAdmonish :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person superior :: "'p"
  assumes "under person superior"
    "actsForGood person superior"
    "respectful person superior"
    "\<forall> a b. under a b \<longrightarrow> actsForGood a b \<longrightarrow> respectful a b \<longrightarrow> mayAdmonish a b"
  shows "mayAdmonish person superior"
  using assms by (rule a_subordinate_can_offer_a_superior_a_respectful_appeal)

lemma a_particular_advantage_of_judgment_does_not_imply_global_superiority_over_a_prelate:
  fixes soundIn :: "'p \<Rightarrow> 'm \<Rightarrow> bool"
    and adviser superior :: "'p"
    and one other :: "'m"
  assumes "soundIn adviser one \<and> \<not> soundIn superior one"
    "soundIn superior other \<and> \<not> soundIn adviser other"
  shows "\<not> (\<forall> m. soundIn adviser m \<longrightarrow> soundIn superior m) \<and> \<not> (\<forall> m. soundIn superior m \<longrightarrow> soundIn adviser m)"
  using assms by (rule two_people_can_each_have_a_capacity_the_other_lacks_under_different_respects)

lemma a_past_fault_does_not_by_itself_cancel_the_precept_in_a_case_where_it_applies:
  fixes hasPreviouslySinned ordinarilyBound exempt :: "'p \<Rightarrow> bool"
    and adviser :: "'p"
  assumes "hasPreviouslySinned adviser"
    "ordinarilyBound adviser"
    "\<forall> p. ordinarilyBound p \<longrightarrow> hasPreviouslySinned p \<longrightarrow> \<not> exempt p"
  shows "ordinarilyBound adviser \<and> \<not> exempt adviser"
  using assms by blast

lemma the_argument_from_bodily_alms_transfers_a_duty_to_the_higher_work_under_a_ranking_principle:
  fixes higherWork :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
    and permissible :: "'w \<Rightarrow> bool"
    and physical spiritual :: "'w"
  assumes "permissible physical"
    "higherWork spiritual physical"
    "\<forall> a b. higherWork a b \<longrightarrow> permissible b \<longrightarrow> permissible a"
  shows "permissible spiritual"
  using assms by blast

lemma first_johns_universality_of_sin_would_leave_no_adviser_if_every_fault_disqualified:
  fixes sinful mayAdvise :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. sinful p"
    "\<forall> p. sinful p \<longrightarrow> \<not> mayAdvise p"
  shows "\<not> (\<exists> p. mayAdvise p)"
  using assms by blast

lemma romans_applies_the_same_judgment_to_a_person_who_practices_what_they_condemn:
  fixes commits :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and condemnedByOwnRule :: "'p \<Rightarrow> bool"
    and speaker other :: "'p"
    and fault :: "'f"
  assumes "commits speaker fault \<and> commits other fault"
    "\<forall> p. commits p fault \<longrightarrow> condemnedByOwnRule p"
  shows "condemnedByOwnRule speaker \<and> condemnedByOwnRule other"
  using assms by blast

lemma an_adviser_aware_of_sharing_the_fault_can_address_the_call_to_repentance_to_both_people:
  fixes needsRepentance invited :: "'p \<Rightarrow> bool"
    and speaker hearer :: "'p"
  assumes "needsRepentance speaker"
    "needsRepentance hearer"
    "\<forall> p. needsRepentance p \<longrightarrow> invited p"
  shows "invited speaker \<and> invited hearer"
  using assms by (rule sharing_a_fault_allows_a_humble_invitation_to_joint_repentance)

lemma the_medical_analogy_imposes_continued_fraternal_correction_only_if_the_two_roles_have_the_same_obligation:
  fixes boundDespiteResistance :: "'r \<Rightarrow> bool"
    and relevantAnalogy :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and physician adviser :: "'r"
  assumes "boundDespiteResistance physician"
    "relevantAnalogy physician adviser"
    "\<forall> x y. relevantAnalogy x y \<longrightarrow> boundDespiteResistance x \<longrightarrow> boundDespiteResistance y"
  shows "boundDespiteResistance adviser"
  using assms by blast

lemma jeromes_rule_about_the_truth_of_life_is_conclusive_if_the_action_remains_required_in_the_adverse_case:
  fixes belongsToRightLife mayOmitForScandal :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "belongsToRightLife warning"
    "\<forall> a. belongsToRightLife a \<longrightarrow> \<not> mayOmitForScandal a"
  shows "\<not> mayOmitForScandal warning"
  using assms by blast

lemma reversing_the_rule_from_romans_requires_a_new_premise_about_omitting_good_to_avoid_harm:
  fixes goodInThisCase neglectToAvoidHarm :: "'a \<Rightarrow> bool"
    and admonition :: "'a"
  assumes "goodInThisCase admonition"
    "\<forall> a. goodInThisCase a \<longrightarrow> \<not> neglectToAvoidHarm a"
  shows "\<not> neglectToAvoidHarm admonition"
  using assms by blast

lemma the_gloss_on_proverbs_uses_the_danger_to_the_recipients_good_as_reason_to_withhold_a_counterproductive_warning:
  fixes worsens aptForAmendment requiredAsRemedy :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "worsens warning"
    "\<forall> a. worsens a \<longrightarrow> \<not> aptForAmendment a"
    "\<forall> a. requiredAsRemedy a \<longrightarrow> aptForAmendment a"
  shows "\<not> requiredAsRemedy warning"
  using assms by (rule a_remedy_likely_to_worsen_the_fault_fails_its_own_end)

lemma the_historical_medical_analogy_has_a_feature_absent_from_simple_fraternal_advice:
  fixes hasCoerciveOffice :: "'r \<Rightarrow> bool"
    and roleInAnalogy fraternal :: "'r"
  assumes "hasCoerciveOffice roleInAnalogy"
    "\<not> hasCoerciveOffice fraternal"
  shows "roleInAnalogy \<noteq> fraternal"
  using assms by blast

lemma a_warning_likely_to_defeat_amendment_falls_outside_the_affirmative_precept_as_a_remedy:
  fixes worsens aptForAmendment commandedAsRemedy :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "worsens warning"
    "\<forall> a. worsens a \<longrightarrow> \<not> aptForAmendment a"
    "\<forall> a. commandedAsRemedy a \<longrightarrow> aptForAmendment a"
  shows "\<not> commandedAsRemedy warning"
  using assms by (rule a_remedy_likely_to_worsen_the_fault_fails_its_own_end)

lemma omitting_a_means_that_defeats_its_end_need_not_omit_a_good_under_that_description:
  fixes frustratesAmendment aptToAmend goodAsRemedy :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "frustratesAmendment warning"
    "\<forall> a. frustratesAmendment a \<longrightarrow> \<not> aptToAmend a"
    "\<forall> a. goodAsRemedy a \<longrightarrow> aptToAmend a"
  shows "\<not> goodAsRemedy warning"
  using assms by blast

end
