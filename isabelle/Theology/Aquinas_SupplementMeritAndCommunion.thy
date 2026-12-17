theory Aquinas_SupplementMeritAndCommunion
  imports Aquinas_SupplementSensationAndAffliction
begin

lemma the_sowing_principle_excludes_harvesting_anothers_work_if_the_harvest_is_the_personal_lot_of_eternal_life:
  fixes one other :: "'e"
    and plantedBy reapedBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and harvest :: "'e"
  assumes "(\<forall> p. reapedBy harvest p \<longrightarrow> plantedBy harvest p)"
      "\<not> plantedBy harvest one"
      "plantedBy harvest other"
  shows "\<not> reapedBy harvest one \<and> plantedBy harvest other"
  using assms by blast

lemma the_psalms_principle_of_personal_desert_blocks_credit_for_an_unrelated_act_if_all_benefit_is_an_award_for_ones_own_act:
  fixes recipient work :: "'e"
    and ownWork creditedAsDesert :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> p w. creditedAsDesert p w \<longrightarrow> ownWork p w)"
      "\<not> ownWork recipient work"
  shows "\<not> creditedAsDesert recipient work"
  using assms by blast

lemma voluntary_action_as_a_condition_of_praise_does_not_by_itself_transfer_the_exclusion_of_praise_to_every_benefit:
  fixes helper recipient :: "'e"
    and praised gainsBenefit :: "'e \<Rightarrow> bool"
  assumes "praised helper"
      "\<not> praised recipient \<and> gainsBenefit recipient"
  shows "\<not> ((\<forall> p. gainsBenefit p \<longrightarrow> praised p)) \<and> helper \<noteq> recipient"
  using assms by auto

lemma the_ezekiel_objection_requires_symmetry_between_imposing_a_loss_and_granting_a_benefit_to_another:
  fixes recipient :: "'e"
    and liableForAnother receivesUnowedGift :: "'e \<Rightarrow> bool"
  assumes "\<not> liableForAnother recipient \<and> receivesUnowedGift recipient"
  shows "\<not> ((\<forall> p. receivesUnowedGift p \<longrightarrow> liableForAnother p))"
  using assms by blast

lemma the_psalmists_profession_of_participation_supplies_a_counterexample_to_total_isolation_of_the_faithful:
  fixes psalmist other :: "'e"
    and participatesWith :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "participatesWith psalmist other"
  shows "\<not> ((\<forall> p q. \<not> participatesWith p q))"
  using assms by blast

lemma the_body_analogy_connects_two_members_to_mutual_help_through_their_common_bond_of_charity:
  fixes one other body :: "'e"
    and memberOf canHelp :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "memberOf one body \<and> memberOf other body"
      "(\<forall> x y b. memberOf x b \<longrightarrow> memberOf y b \<longrightarrow> canHelp x y)"
  shows "canHelp one other"
  using assms by blast

datatype route_of_suffrage = MeritRoute | PetitionRoute
datatype object_of_suffrage = EssentialStatus | IncidentalGood
datatype phase_of_recipient = WayfarerPhase | DepartedPhase
fun available_from_another :: "route_of_suffrage \<Rightarrow> object_of_suffrage \<Rightarrow> phase_of_recipient \<Rightarrow> bool" where
 "available_from_another MeritRoute EssentialStatus p = False" |
 "available_from_another PetitionRoute EssentialStatus WayfarerPhase = True" |
 "available_from_another PetitionRoute EssentialStatus DepartedPhase = False" |
 "available_from_another r IncidentalGood p = True"
lemma anothers_merit_cannot_acquire_essential_status_whereas_petition_for_a_wayfarer_and_either_route_to_an_incidental_good_remain_open:
 "(\<forall>p. \<not> available_from_another MeritRoute EssentialStatus p) \<and> available_from_another PetitionRoute EssentialStatus WayfarerPhase \<and> (\<forall>r p. available_from_another r IncidentalGood p)"
 by simp

lemma a_petition_for_grace_can_contribute_to_another_persons_final_good_through_that_persons_own_acts:
  fixes petition grace personalAct harvest :: "'e"
    and obtainsGrace enables merits :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "obtainsGrace petition grace \<and> enables grace personalAct \<and> merits personalAct harvest"
  shows "(\<exists> g a. obtainsGrace petition g \<and> enables g a \<and> merits a harvest)"
  using assms by blast

lemma shared_charity_or_an_explicit_gift_can_supply_the_relation_under_which_anothers_satisfaction_is_accepted:
  fixes work beneficiary :: "'e"
    and offeredFor commonInCharity canCountFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "offeredFor work beneficiary \<or> commonInCharity work beneficiary"
      "(\<forall> w p. offeredFor w p \<longrightarrow> canCountFor w p)"
      "(\<forall> w p. commonInCharity w p \<longrightarrow> canCountFor w p)"
  shows "canCountFor work beneficiary"
  using assms by blast

lemma anothers_distinct_act_can_be_a_ground_of_indirect_praise_when_the_person_advised_or_assisted_in_it:
  fixes adviser work :: "'e"
    and advises ownExecution indirectPraise :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "advises adviser work \<and> \<not> ownExecution adviser work"
      "(\<forall> p w. advises p w \<longrightarrow> indirectPraise p w)"
  shows "indirectPraise adviser work \<and> \<not> ownExecution adviser work"
  using assms by blast

lemma a_voluntary_gift_can_increase_a_persons_holding_without_depriving_any_part_of_what_was_due_to_that_person:
  fixes owed gift :: "nat"
  assumes "0 < gift"
  shows "owed < owed + gift \<and> owed \<le> owed + gift"
  using assms by arith

lemma reward_measured_by_acts_during_embodied_life_does_not_exclude_a_later_help_grounded_in_a_capacity_acquired_there:
  fixes life later :: "'e"
    and acquiredEligibility exercisesBenefit :: "'e \<Rightarrow> bool"
    and groundedIn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "acquiredEligibility life \<and> groundedIn later life"
      "exercisesBenefit later"
  shows "(\<exists> prior. acquiredEligibility prior \<and> groundedIn later prior \<and> exercisesBenefit later)"
  using assms by blast

lemma works_that_follow_the_dead_need_not_exhaust_all_auxiliary_acts_later_offered_on_their_behalf:
  fixes earlier later :: "'e"
    and ownWork offeredFor :: "'e \<Rightarrow> bool"
  assumes "ownWork earlier \<and> \<not> ownWork later"
      "offeredFor later"
  shows "\<not> ((\<forall> w. offeredFor w \<longrightarrow> ownWork w)) \<and> ownWork earlier"
  using assms by blast

lemma the_end_of_wayfaring_excludes_a_change_of_essential_status_under_the_principle_invoked_from_job:
  fixes dead :: "'e"
    and wayfarer canChangeStatus :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. canChangeStatus p \<longrightarrow> wayfarer p)"
      "\<not> wayfarer dead"
  shows "\<not> canChangeStatus dead"
  using assms by blast

lemma cessation_of_shared_civil_life_does_not_entail_cessation_of_every_bond_if_charity_survives_death:
  fixes living dead :: "'e"
    and civil spiritual :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> civil living dead \<and> spiritual living dead"
  shows "\<not> ((\<forall> x y. \<not> civil x y \<longrightarrow> \<not> spiritual x y))"
  using assms by blast

lemma the_commendation_of_prayer_for_the_dead_supports_its_possible_use_if_the_commended_act_would_otherwise_be_futile:
  fixes prayer :: "'e"
    and commended canHelp :: "'e \<Rightarrow> bool"
  assumes "commended prayer"
      "(\<forall> p. commended p \<longrightarrow> canHelp p)"
  shows "canHelp prayer"
  using assms by blast

lemma the_concurrence_of_liturgical_testimonies_provides_one_common_practice_without_making_their_historical_claims_identical:
  fixes augustine damascene dionysius practice :: "'e"
    and witnesses :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "witnesses augustine practice \<and> witnesses damascene practice \<and> witnesses dionysius practice"
  shows "(\<exists> rite. witnesses augustine rite \<and> witnesses damascene rite \<and> witnesses dionysius rite)"
  using assms by blast

lemma the_departed_case_in_the_previous_classification_allows_incidental_help_and_closes_both_routes_to_a_new_essential_status:
 "available_from_another r IncidentalGood DepartedPhase \<and> \<not> available_from_another r EssentialStatus DepartedPhase"
 using anothers_merit_cannot_acquire_essential_status_whereas_petition_for_a_wayfarer_and_either_route_to_an_incidental_good_remain_open by (cases r; simp)

lemma eligibility_acquired_in_life_and_the_later_timing_of_a_benefit_can_be_distinguished_from_the_final_award:
  fixes eligibility aid finalJudgment :: "nat"
  assumes "eligibility < aid \<and> aid < finalJudgment"
  shows "eligibility < finalJudgment \<and> aid \<noteq> finalJudgment"
  using assms by arith

lemma a_work_done_for_a_recipient_can_belong_to_that_recipient_by_intention_without_having_been_performed_by_them:
  fixes recipient act :: "'e"
    and doneFor executedBy countsFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "doneFor act recipient \<and> \<not> executedBy act recipient"
      "(\<forall> a p. doneFor a p \<longrightarrow> countsFor a p)"
  shows "countsFor act recipient \<and> \<not> executedBy act recipient"
  using assms by blast

lemma a_fixed_final_destination_and_a_shortenable_delay_are_compatible_without_acquiring_a_new_status:
  fixes one other :: "'e"
    and destination delay :: "'e \<Rightarrow> nat"
  assumes "destination one = destination other"
      "delay other < delay one"
  shows "destination one = destination other \<and> delay one \<noteq> delay other"
  using assms by auto

lemma spiritual_communion_can_remain_when_the_shared_practices_of_civil_life_cease:
  fixes living dead :: "'e"
    and civilLife unitedInCharity :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> civilLife living dead"
      "unitedInCharity living dead"
  shows "unitedInCharity living dead \<and> \<not> civilLife living dead"
  using assms by blast

end
