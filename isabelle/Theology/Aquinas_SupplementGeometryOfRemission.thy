theory Aquinas_SupplementGeometryOfRemission
  imports Aquinas_SupplementAgentsAndSatisfaction
begin

lemma the_maccabean_case_requires_more_than_the_finding_of_objects_to_establish_unrepented_idolatry_at_death:
  fixes soldier :: "'e"
    and objectsFound unrepentedIdolatryAtDeath :: "'e \<Rightarrow> bool"
  assumes "objectsFound soldier \<and> \<not> unrepentedIdolatryAtDeath soldier"
  shows "\<not> ((\<forall> p. objectsFound p \<longrightarrow> unrepentedIdolatryAtDeath p))"
  using assms by blast

lemma a_broader_sense_of_damnation_allows_mitigation_language_without_mitigation_of_final_penalty:
  fixes purgation :: "'e"
    and calledDamnation finalPenalty :: "'e \<Rightarrow> bool"
  assumes "calledDamnation purgation \<and> \<not> finalPenalty purgation"
  shows "\<not> ((\<forall> p. calledDamnation p \<longrightarrow> finalPenalty p))"
  using assms by blast

lemma the_ability_to_pray_for_a_living_sinners_conversion_does_not_transfer_if_conversion_requires_wayfaring:
  fixes living departed :: "'e"
    and canChangeToGrace :: "'e \<Rightarrow> bool"
  assumes "canChangeToGrace living \<and> \<not> canChangeToGrace departed"
  shows "living \<noteq> departed"
  using assms by auto

lemma the_report_about_macarius_does_not_identify_every_comfort_with_a_reduction_in_penalty:
  fixes reported :: "'e"
    and occasionOfComfort reducedPenalty :: "'e \<Rightarrow> bool"
  assumes "occasionOfComfort reported \<and> \<not> reducedPenalty reported"
  shows "\<not> ((\<forall> s. occasionOfComfort s \<longrightarrow> reducedPenalty s))"
  using assms by blast

lemma a_reported_remission_concerning_trajan_does_not_yield_a_general_rule_without_final_assignment_and_generalizability:
  fixes trajan :: "'e"
    and reportedRemission finallyAssigned :: "'e \<Rightarrow> bool"
  assumes "reportedRemission trajan \<and> \<not> finallyAssigned trajan"
  shows "\<not> ((\<forall> p. reportedRemission p \<longrightarrow> finallyAssigned p))"
  using assms by blast

lemma the_dionysian_constraint_on_hierarchical_prayer_excludes_a_request_that_would_contradict_the_divine_order:
  fixes petition :: "'e"
    and accordsWithOrder authorized :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. authorized p \<longrightarrow> accordsWithOrder p)"
      "\<not> accordsWithOrder petition"
  shows "\<not> authorized petition"
  using assms by blast

lemma gregorys_argument_extends_the_same_reason_for_omitting_prayer_to_those_known_to_be_finally_assigned:
  fixes persons angels :: "'e"
    and knownFinal prayedForRemission :: "'e \<Rightarrow> bool"
  assumes "knownFinal persons \<and> knownFinal angels"
      "(\<forall> s. knownFinal s \<longrightarrow> \<not> prayedForRemission s)"
  shows "\<not> prayedForRemission persons \<and> \<not> prayedForRemission angels"
  using assms by blast

lemma the_augustinian_condition_on_faith_working_through_charity_excludes_the_final_case_under_the_contrarys_classification:
  fixes finallyCondemned :: "'e"
    and helps departedInCharity :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. helps p \<longrightarrow> departedInCharity p)"
      "\<not> departedInCharity finallyCondemned"
  shows "\<not> helps finallyCondemned"
  using assms by blast

lemma repeated_removal_of_a_quarter_of_the_remainder_leaves_a_positive_but_strictly_smaller_fraction_at_each_finite_step:
 fixes n :: nat
 shows "0 < (3::nat)^n \<and> (3::nat)^(n+1) < 4*3^n"
 by (simp add: power_Suc; arith)

lemma neither_an_interruption_nor_a_reduced_penal_intensity_follows_under_the_authors_fixed_fault_premise:
  fixes earlier later :: "'e"
    and fault penalty :: "'e \<Rightarrow> nat"
  assumes "fault earlier = fault later"
      "(\<forall> x y. fault x = fault y \<longrightarrow> penalty x = penalty y)"
      "0 < penalty earlier"
  shows "0 < penalty later \<and> \<not> penalty later < penalty earlier"
  proof -
    have same: "penalty earlier = penalty later" using assms(2)[rule_format, of earlier later] assms(1) by blast
    with assms(3) show ?thesis by arith
  qed

lemma either_absence_of_idolatrous_intent_or_repentance_blocks_the_argument_to_unrepented_idolatry:
  fixes soldiers :: "'e"
    and idolatrous repented :: "'e \<Rightarrow> bool"
  assumes "\<not> idolatrous soldiers \<or> repented soldiers"
  shows "\<not> (idolatrous soldiers \<and> \<not> repented soldiers)"
  using assms by blast

lemma full_and_partial_relief_are_both_possible_for_a_finite_purgatorial_debt:
  fixes debt credit :: "nat"
  assumes "0 < credit \<and> credit < debt"
  shows "debt - debt = 0 \<and> 0 < debt - credit \<and> debt - credit < debt"
  using assms by arith

lemma greater_need_and_a_greater_capacity_for_conversion_can_belong_to_different_recipients:
  fixes needLiving needDead :: "nat"
    and livingCanConvert deadCanConvert :: "bool"
  assumes "needLiving < needDead"
      "livingCanConvert \<and> \<not> deadCanConvert"
  shows "needLiving < needDead \<and> livingCanConvert \<and> \<not> deadCanConvert"
  using assms by blast

lemma permission_to_see_other_sufferers_can_satisfy_an_immediate_wish_without_a_change_in_penal_measure:
  fixes before after :: "'e"
    and maySeeOthers :: "'e \<Rightarrow> bool"
    and penalMeasure :: "'e \<Rightarrow> nat"
  assumes "\<not> maySeeOthers before \<and> maySeeOthers after"
      "penalMeasure before = penalMeasure after"
  shows "before \<noteq> after \<and> penalMeasure before = penalMeasure after"
  using assms by auto

lemma a_return_to_life_before_conversion_leaves_room_for_a_changed_present_sentence_without_reversing_a_final_assignment:
  fixes returnToLife receivesGrace remission :: "nat"
  assumes "returnToLife < receivesGrace \<and> receivesGrace < remission"
  shows "returnToLife < remission"
  using assms by arith

lemma placing_purgatory_under_a_broad_regional_name_does_not_transmit_a_rule_limited_to_the_final_penal_state:
  fixes purgatory :: "'e"
    and calledInferi final :: "'e \<Rightarrow> bool"
  assumes "calledInferi purgatory \<and> \<not> final purgatory"
  shows "\<not> ((\<forall> x. calledInferi x \<longrightarrow> final x))"
  using assms by blast

lemma complete_discharge_of_a_finite_debt_does_not_show_that_no_payment_was_made:
  fixes debt substitutedPayment :: "nat"
  assumes "substitutedPayment = debt"
      "0 < debt"
  shows "debt - substitutedPayment = 0 \<and> 0 < substitutedPayment"
  using assms by arith

lemma a_change_of_liability_is_a_change_concerning_the_recipient_even_when_another_person_supplies_the_payment:
  fixes debt paid :: "nat"
  assumes "0 < paid \<and> paid \<le> debt"
  shows "debt - paid < debt"
  using assms by arith

lemma a_delayed_executor_cannot_deliver_a_performed_works_effect_while_it_is_needed_if_it_is_performed_only_after_release:
  fixes ordered released executed :: "nat"
  assumes "ordered < released \<and> released < executed"
  shows "\<not> executed \<le> released \<and> ordered < executed"
  using assms by arith

lemma the_augustinian_condition_and_the_articles_identification_of_the_purgatorial_case_yield_a_recipient_of_suffrage:
  fixes recipient :: "'e"
    and intermediate canBenefit :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. intermediate p \<longrightarrow> canBenefit p)"
      "intermediate recipient"
  shows "canBenefit recipient"
  using assms by blast

lemma holy_living_and_remaining_stains_can_jointly_identify_the_objects_of_the_priests_intercession:
  fixes recipient :: "'e"
    and livedWell remainingStain prayedFor :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. livedWell p \<longrightarrow> remainingStain p \<longrightarrow> prayedFor p)"
      "livedWell recipient \<and> remainingStain recipient"
  shows "prayedFor recipient"
  using assms by blast

lemma the_unfinished_portion_of_satisfaction_is_reduced_by_a_credit_accepted_from_another_and_extinguished_when_that_credit_covers_it:
  fixes owed alreadyPaid furtherCredit :: "nat"
  assumes "alreadyPaid < owed"
      "owed - alreadyPaid \<le> furtherCredit"
  shows "0 < owed - alreadyPaid \<and> (owed - alreadyPaid) - furtherCredit = 0"
  using assms by arith

lemma a_changed_announcement_and_an_unchanged_governing_plan_can_have_distinct_subjects:
  fixes before after :: "'e"
    and sentence plan :: "'e \<Rightarrow> nat"
  assumes "sentence before \<noteq> sentence after"
      "plan before = plan after"
  shows "\<not> ((\<forall> x y. sentence x \<noteq> sentence y \<longrightarrow> plan x \<noteq> plan y))"
  using assms by blast

lemma extinction_after_substituted_satisfaction_keeps_the_credited_payment_positive:
  fixes debt credit :: "nat"
  assumes "0 < debt"
      "debt \<le> credit"
  shows "debt - credit = 0 \<and> 0 < credit"
  using assms by arith

lemma removing_the_residual_liability_removes_an_impediment_to_glory_when_that_liability_is_its_only_ground:
  fixes soul :: "'e"
    and outstanding impeded :: "'e \<Rightarrow> bool"
  assumes "(\<forall> s. impeded s \<longrightarrow> outstanding s)"
      "\<not> outstanding soul"
  shows "\<not> impeded soul"
  using assms by blast

lemma the_ordering_agent_and_the_executor_may_contribute_at_distinct_times_with_release_between_them:
  fixes instruction release execution :: "nat"
  assumes "instruction < release \<and> release < execution"
  shows "instruction < execution \<and> \<not> execution \<le> release"
  using assms by arith

end
