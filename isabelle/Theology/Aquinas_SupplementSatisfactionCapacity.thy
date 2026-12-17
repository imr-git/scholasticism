theory Aquinas_SupplementSatisfactionCapacity
  imports Aquinas_SupplementSatisfactionJustice
begin

lemma finite_works_cannot_meet_a_demand_exceeding_every_finite_measure:
  fixes size :: "'e \<Rightarrow> nat"
    and meetsDemand :: "'e \<Rightarrow> bool"
    and requiredAbove :: "nat \<Rightarrow> bool"
  assumes "(\<forall> n. requiredAbove n)"
      "(\<forall> x. requiredAbove (size x) \<longrightarrow> \<not> meetsDemand x)"
  shows "\<not> ((\<exists> x. meetsDemand x))"
  using assms by blast

lemma a_servants_inability_to_give_back_depends_on_the_absence_of_any_disposable_act:
  fixes disposable compensates :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. \<not> disposable x)"
      "(\<forall> x. compensates x \<longrightarrow> disposable x)"
  shows "\<not> ((\<exists> x. compensates x))"
  using assms by blast

lemma a_budget_short_of_its_first_debt_is_short_of_the_combined_debts:
  fixes resources firstDebt furtherDebt :: "nat"
  assumes "resources < firstDebt"
  shows "resources < firstDebt + furtherDebt"
  using assms by simp

lemma later_service_cannot_restore_the_numerical_identity_of_a_lost_hour:
  fixes missed presentHour :: "nat"
  assumes "missed < presentHour"
  shows "missed \<noteq> presentHour"
  using assms by simp

lemma guilt_order_transfers_an_impossibility_only_if_reparability_follows_that_order:
  fixes original personal :: "'e"
    and canRepair :: "'e \<Rightarrow> bool"
    and lessPersonalGuilt :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "lessPersonalGuilt original personal"
      "\<not> canRepair original"
      "(\<forall> x y. lessPersonalGuilt x y \<longrightarrow> canRepair y \<longrightarrow> canRepair x)"
  shows "\<not> canRepair personal"
  using assms by blast

lemma the_command_of_penitential_fruits_implies_their_possibility_under_jeromes_principle:
  fixes penitentialFruits :: "'e"
    and enjoined possible :: "'e \<Rightarrow> bool"
  assumes "enjoined penitentialFruits"
      "(\<forall> x. enjoined x \<longrightarrow> possible x)"
  shows "(\<exists> x. enjoined x \<and> possible x)"
  using assms by blast

lemma acceptance_of_reparation_extends_to_the_more_merciful_judge_under_the_stated_rule:
  fixes human divineJudge :: "'e"
    and work :: "'f"
    and atLeastAsMerciful :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and canAccept :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "canAccept human work"
      "atLeastAsMerciful divineJudge human"
      "(\<forall> x y w. atLeastAsMerciful x y \<longrightarrow> canAccept y w \<longrightarrow> canAccept x w)"
  shows "canAccept divineJudge work"
  using assms by blast

lemma equal_penalty_and_pleasure_supply_a_candidate_under_the_reciprocity_criterion:
  fixes costlyWork :: "'e"
    and penalty :: "'e \<Rightarrow> nat"
    and pleasure :: "nat"
    and qualifies :: "'e \<Rightarrow> bool"
  assumes "penalty costlyWork = pleasure"
      "(\<forall> x. penalty x = pleasure \<longrightarrow> qualifies x)"
  shows "(\<exists> x. qualifies x)"
  using assms by blast

lemma grace_through_the_mediator_can_make_a_finite_offering_acceptable_as_reparation:
  fixes work :: "'e"
    and formedByGrace offeredThroughMediator accepted :: "'e \<Rightarrow> bool"
  assumes "offeredThroughMediator work"
      "(\<forall> x. offeredThroughMediator x \<longrightarrow> formedByGrace x)"
      "(\<forall> x. formedByGrace x \<longrightarrow> accepted x)"
  shows "accepted work"
  using assms by blast

lemma divine_origin_and_free_disposal_can_belong_to_the_same_human_act:
  fixes choice :: "'e"
    and givenByGod underFreeDisposal :: "'e \<Rightarrow> bool"
  assumes "givenByGod choice"
      "underFreeDisposal choice"
  shows "\<not> ((\<forall> x. givenByGod x \<longrightarrow> \<not> underFreeDisposal x))"
  using assms by blast

lemma capacity_beyond_the_commanded_measure_allows_an_additional_positive_offering:
  fixes required freelyAdded :: "nat"
  assumes "0 < freelyAdded"
  shows "required < required + freelyAdded"
  using assms by simp

lemma a_later_reparative_act_does_not_require_identity_with_the_lost_time:
  fixes pastTime laterTime :: "nat"
    and replacesOmittedService :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "pastTime < laterTime"
      "replacesOmittedService laterTime pastTime"
  shows "pastTime \<noteq> laterTime \<and> replacesOmittedService laterTime pastTime"
  using assms by auto

lemma personal_guilt_and_damage_to_a_common_nature_need_not_rank_two_faults_in_the_same_order:
  fixes original personal :: "'e"
    and guilt damageToNature :: "'e \<Rightarrow> nat"
  assumes "guilt original < guilt personal"
      "damageToNature personal < damageToNature original"
  shows "\<not> ((\<forall> x y. guilt x < guilt y \<longrightarrow> damageToNature x \<le> damageToNature y))"
  using assms by fastforce

lemma personal_attribution_of_merit_would_exclude_transferred_payment_if_every_payment_were_the_recipients_merit:
  fixes donor debtor :: "'e"
    and meritsFor paysFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. meritsFor x y \<longrightarrow> x = y)"
      "donor \<noteq> debtor"
      "(\<forall> x y. paysFor x y \<longrightarrow> meritsFor x y)"
  shows "\<not> paysFor donor debtor"
  using assms by blast

lemma the_nontransferability_of_contrition_reaches_satisfaction_only_if_the_two_share_the_same_transfer_rule:
  fixes donor debtor :: "'e"
    and canBeContriteFor canSatisfyFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> canBeContriteFor donor debtor"
      "(\<forall> x y. canSatisfyFor x y \<longrightarrow> canBeContriteFor x y)"
  shows "\<not> canSatisfyFor donor debtor"
  using assms by blast

lemma identifying_personal_merit_with_personal_debt_payment_would_double_credit_an_offering:
  fixes work :: "'e"
    and paysForNeighbor meritsForAgent paysForAgent :: "'e \<Rightarrow> bool"
  assumes "paysForNeighbor work"
      "meritsForAgent work"
      "(\<forall> x. meritsForAgent x \<longrightarrow> paysForAgent x)"
  shows "paysForNeighbor work \<and> paysForAgent work"
  using assms by blast

lemma treating_an_undertaking_as_discharge_would_release_the_debtor_even_with_payment_outstanding:
  fixes debt :: "'e"
    and assumedByAnother stillUnpaid released :: "'e \<Rightarrow> bool"
  assumes "assumedByAnother debt"
      "stillUnpaid debt"
      "(\<forall> x. assumedByAnother x \<longrightarrow> released x)"
  shows "released debt \<and> stillUnpaid debt"
  using assms by blast

lemma a_penitential_burden_falls_under_galatians_exhortation_on_the_reading_proposed:
  fixes penance :: "'e"
    and neighborsBurden mayBear :: "'e \<Rightarrow> bool"
  assumes "neighborsBurden penance"
      "(\<forall> x. neighborsBurden x \<longrightarrow> mayBear x)"
  shows "mayBear penance"
  using assms by blast

lemma charitable_payment_of_a_friends_debt_gives_the_human_instance_of_the_comparison:
  fixes friendsDebt :: "'e"
    and mayPayBeforeMen mayPayBeforeGod :: "'e \<Rightarrow> bool"
  assumes "mayPayBeforeMen friendsDebt"
      "(\<forall> x. mayPayBeforeMen x \<longrightarrow> mayPayBeforeGod x)"
  shows "(\<exists> x. mayPayBeforeMen x \<and> mayPayBeforeGod x)"
  using assms by blast

lemma a_better_disposed_debtor_with_a_larger_penalty_refutes_a_simple_disposition_measure_for_temporal_debt:
  fixes better worse :: "'e"
    and disposition temporalDebt :: "'e \<Rightarrow> nat"
  assumes "disposition worse < disposition better"
      "temporalDebt worse < temporalDebt better"
  shows "\<not> ((\<forall> x y. disposition x < disposition y \<longrightarrow> temporalDebt y \<le> temporalDebt x))"
  using assms by fastforce

lemma grace_given_to_the_sacramental_recipient_excludes_receiving_that_sacrament_for_a_distinct_neighbor:
  fixes agent neighbor :: "'e"
    and event :: "'f"
    and receives derivesSacramentalGrace :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "receives agent event"
      "(\<forall> x y e. receives x e \<longrightarrow> derivesSacramentalGrace y e \<longrightarrow> x = y)"
      "agent \<noteq> neighbor"
  shows "\<not> derivesSacramentalGrace neighbor event"
  using assms by blast

lemma the_amount_used_up_on_one_debt_cannot_cover_that_debt_plus_a_positive_second_debt:
  fixes payment neighborsDebt ownDebt :: "nat"
  assumes "payment = neighborsDebt"
      "0 < ownDebt"
  shows "payment < neighborsDebt + ownDebt"
  using assms by simp

lemma breach_of_an_undertaking_and_commission_of_the_original_fault_have_distinct_grounds:
  fixes debtor guarantor :: "'e"
    and offense omission :: "'f"
    and liableFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "liableFor debtor offense"
      "liableFor guarantor omission"
      "offense \<noteq> omission"
  shows "(\<exists> x y. x \<noteq> y \<and> liableFor debtor x \<and> liableFor guarantor y)"
  using assms by blast

end
