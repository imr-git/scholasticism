theory Aquinas_SupplementReparationAndCharity
  imports Aquinas_SupplementSatisfactionCapacity
begin

lemma separate_occurrence_of_faults_would_allow_separate_pardons_only_if_the_two_kinds_of_independence_agreed:
  fixes firstFault furtherFault :: "'e"
    and canOccurWithout canBePardonedWithout :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "canOccurWithout firstFault furtherFault"
      "(\<forall> x y. canOccurWithout x y \<longrightarrow> canBePardonedWithout x y)"
  shows "canBePardonedWithout firstFault furtherFault"
  using assms by blast

lemma the_payment_of_a_single_debt_yields_the_objection_only_if_divine_mercy_accepts_the_same_kind_of_partial_settlement:
  fixes settlement :: "'e"
    and acceptedForOneDebt acceptedForOneOffense :: "'e \<Rightarrow> bool"
  assumes "acceptedForOneDebt settlement"
      "(\<forall> x. acceptedForOneDebt x \<longrightarrow> acceptedForOneOffense x)"
  shows "acceptedForOneOffense settlement"
  using assms by blast

lemma restraint_in_one_domain_does_not_establish_reform_in_every_domain:
  fixes agent :: "'e"
    and restrainsLust persistsInAvarice :: "'e \<Rightarrow> bool"
  assumes "restrainsLust agent"
      "persistsInAvarice agent"
  shows "\<not> ((\<forall> x. restrainsLust x \<longrightarrow> \<not> persistsInAvarice x))"
  using assms by blast

lemma the_unaccepted_contentious_fast_is_a_counterexample_to_reparation_by_an_external_fast_alone:
  fixes contentiousFast :: "'e"
    and fast accepted satisfactory :: "'e \<Rightarrow> bool"
  assumes "fast contentiousFast"
      "\<not> accepted contentiousFast"
      "(\<forall> x. satisfactory x \<longrightarrow> accepted x)"
  shows "\<not> ((\<forall> x. fast x \<longrightarrow> satisfactory x))"
  using assms by blast

lemma a_retained_grave_fault_blocks_penitential_healing_through_the_loss_of_grace:
  fixes person :: "'e"
    and retainsGrave hasGrace healed :: "'e \<Rightarrow> bool"
  assumes "retainsGrave person"
      "(\<forall> x. retainsGrave x \<longrightarrow> \<not> hasGrace x)"
      "(\<forall> x. healed x \<longrightarrow> hasGrace x)"
  shows "\<not> healed person"
  using assms deliberate_retention_of_a_grave_fault_blocks_reconciliation by metis

lemma remissions_have_a_common_condition_even_when_the_faults_can_be_incurred_separately:
  fixes penitent :: "'e"
    and firstFault furtherFault :: "'f"
    and forgiven :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and restored :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x y. forgiven x y \<longleftrightarrow> restored x)"
  shows "forgiven penitent firstFault \<longleftrightarrow> forgiven penitent furtherFault"
  using assms by blast

lemma settling_a_debt_while_friendship_remains_broken_fails_the_condition_for_reconciliation_of_an_offense:
  fixes payment :: "'e"
    and restoresJustice restoresFriendship reconcilesOffense :: "'e \<Rightarrow> bool"
  assumes "restoresJustice payment"
      "\<not> restoresFriendship payment"
      "(\<forall> x. reconcilesOffense x \<longrightarrow> restoresFriendship x)"
  shows "restoresJustice payment \<and> \<not> reconcilesOffense payment"
  using assms by blast

lemma a_retained_vice_that_promotes_another_prevents_complete_removal_of_its_causes:
  fixes retainedVice targetVice :: "'e"
    and promotes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and removed :: "'e \<Rightarrow> bool"
  assumes "promotes retainedVice targetVice"
      "\<not> removed retainedVice"
  shows "\<not> ((\<forall> x. promotes x targetVice \<longrightarrow> removed x))"
  using assms by blast

lemma daniels_counsel_would_show_reparation_without_repentance_only_if_its_injunction_were_effective_in_the_unreformed_state:
  fixes king :: "'e"
    and unrepentant canSatisfyNow :: "'e \<Rightarrow> bool"
  assumes "unrepentant king"
      "canSatisfyNow king"
  shows "\<not> ((\<forall> x. unrepentant x \<longrightarrow> \<not> canSatisfyNow x))"
  using assms by blast

lemma uncertainty_about_charity_would_extend_to_satisfaction_if_the_knower_sees_the_condition:
  fixes person :: "'e"
    and certainOfSatisfaction certainOfCharity :: "'e \<Rightarrow> bool"
  assumes "\<not> certainOfCharity person"
      "(\<forall> x. certainOfSatisfaction x \<longrightarrow> certainOfCharity x)"
  shows "\<not> certainOfSatisfaction person"
  using assms by blast

lemma an_initial_charitable_intention_reaches_a_later_work_only_with_a_continuity_premise:
  fixes initial laterWork :: "'e"
    and formedByCharity continuesIn :: "'e \<Rightarrow> bool"
  assumes "formedByCharity initial"
      "continuesIn laterWork"
      "(\<forall> x y. formedByCharity x \<longrightarrow> continuesIn y \<longrightarrow> formedByCharity y)"
  shows "formedByCharity laterWork"
  using assms by blast

lemma matching_the_quantity_of_a_penalty_can_coexist_with_absence_of_charity:
  fixes work :: "'e"
    and matchesQuantity formedByCharity :: "'e \<Rightarrow> bool"
  assumes "matchesQuantity work"
      "\<not> formedByCharity work"
  shows "\<not> ((\<forall> x. matchesQuantity x \<longrightarrow> formedByCharity x))"
  using assms by blast

lemma charitys_role_in_covering_faults_excludes_works_outside_charity_under_the_contrarys_causal_reading:
  fixes work :: "'e"
    and satisfactory coversFault formedByCharity :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. satisfactory x \<longrightarrow> coversFault x)"
      "(\<forall> x. coversFault x \<longrightarrow> formedByCharity x)"
      "\<not> formedByCharity work"
  shows "\<not> satisfactory work"
  using assms satisfactory_work_requires_the_charity_that_makes_it_acceptable by metis

lemma pauls_example_of_alms_excludes_satisfactory_efficacy_from_an_outward_work_alone:
  fixes gift :: "'e"
    and alms unformed profits :: "'e \<Rightarrow> bool"
  assumes "alms gift"
      "unformed gift"
      "(\<forall> x. alms x \<longrightarrow> unformed x \<longrightarrow> \<not> profits x)"
  shows "(\<exists> x. alms x \<and> \<not> profits x)"
  using assms by blast

lemma a_sequence_of_repentance_and_almsgiving_does_not_place_the_reparative_work_before_repentance:
  fixes repentance alms :: "nat"
  assumes "repentance < alms"
  shows "\<not> alms \<le> repentance"
  using assms by simp

lemma absence_of_certainty_does_not_impose_repetition_where_the_work_was_done_without_conscious_mortal_fault:
  fixes person :: "'e"
    and externallyComplete consciousMortal certainOfFullReparation mustRepeat :: "'e \<Rightarrow> bool"
  assumes "externallyComplete person"
      "\<not> consciousMortal person"
      "\<not> certainOfFullReparation person"
      "(\<forall> x. externallyComplete x \<longrightarrow> \<not> consciousMortal x \<longrightarrow> \<not> mustRepeat x)"
  shows "\<not> certainOfFullReparation person \<and> \<not> mustRepeat person"
  using assms by blast

lemma a_subsequent_interruption_blocks_the_initial_intentions_influence_on_the_later_work:
  fixes laterWork :: "'e"
    and occursAfterBreak derivesForceFromBeginning :: "'e \<Rightarrow> bool"
  assumes "occursAfterBreak laterWork"
      "(\<forall> x. derivesForceFromBeginning x \<longrightarrow> \<not> occursAfterBreak x)"
  shows "\<not> derivesForceFromBeginning laterWork"
  using assms by blast

lemma neither_absolute_equivalence_nor_divine_acceptance_is_available_for_the_specific_unformed_work:
  fixes work :: "'e"
    and equivalent acceptable sufficient :: "'e \<Rightarrow> bool"
  assumes "\<not> equivalent work"
      "\<not> acceptable work"
      "(\<forall> x. sufficient x \<longrightarrow> equivalent x \<or> acceptable x)"
  shows "\<not> sufficient work"
  using assms by blast

end
