theory Aquinas_SupplementFiveReceptacles
  imports Aquinas_SupplementDifferencesOfCondition
begin

lemma one_kind_of_final_bliss_does_not_imply_that_every_departure_from_it_has_the_same_form:
  fixes faultOne faultTwo :: "'e"
    and failsToReach :: "'e \<Rightarrow> bool"
    and kind :: "'e \<Rightarrow> nat"
  assumes "failsToReach faultOne \<and> failsToReach faultTwo"
      "kind faultOne \<noteq> kind faultTwo"
  shows "\<not> ((\<forall> x y. failsToReach x \<longrightarrow> failsToReach y \<longrightarrow> kind x = kind y))"
  using assms by blast

lemma a_common_site_of_meriting_does_not_force_a_common_outcome_of_the_different_acts_performed_there:
  fixes one other :: "'e"
    and siteOfAction destination :: "'e \<Rightarrow> nat"
  assumes "siteOfAction one = siteOfAction other"
      "destination one \<noteq> destination other"
  shows "\<not> ((\<forall> x y. siteOfAction x = siteOfAction y \<longrightarrow> destination x = destination y))"
  using assms by blast

lemma three_general_fault_names_do_not_bound_the_number_of_states_if_a_single_name_admits_several_respects:
  fixes naturalOnly personalAlso :: "'e"
    and faultClass destination :: "'e \<Rightarrow> nat"
  assumes "faultClass naturalOnly = faultClass personalAlso"
      "destination naturalOnly \<noteq> destination personalAlso"
  shows "\<not> ((\<forall> x y. faultClass x = faultClass y \<longrightarrow> destination x = destination y))"
  using assms by blast

lemma the_dark_air_would_enlarge_the_inventory_only_if_a_site_of_angelic_office_were_a_site_of_final_recompense:
  fixes air :: "'e"
    and assignedForOffice recompenseSite :: "'e \<Rightarrow> bool"
  assumes "assignedForOffice air \<and> \<not> recompenseSite air"
  shows "\<not> ((\<forall> p. assignedForOffice p \<longrightarrow> recompenseSite p))"
  using assms by blast

lemma the_earthly_paradise_would_supply_an_additional_receptacle_only_if_translation_ended_the_state_of_wayfaring:
  fixes enoch elias :: "'e"
    and translated wayfarer :: "'e \<Rightarrow> bool"
  assumes "(translated enoch \<and> wayfarer enoch) \<and> (translated elias \<and> wayfarer elias)"
  shows "\<not> ((\<forall> p. translated p \<longrightarrow> \<not> wayfarer p)) \<and> wayfarer elias"
  using assms by blast

lemma if_an_admissible_case_were_in_none_of_the_five_classes_the_fivefold_scheme_would_not_be_exhaustive:
  fixes caseAtDeath :: "'e"
    and admissible heaven hell fathers children purgation :: "'e \<Rightarrow> bool"
  assumes "admissible caseAtDeath"
      "\<not> heaven caseAtDeath \<and> \<not> hell caseAtDeath \<and> \<not> fathers caseAtDeath \<and> \<not> children caseAtDeath \<and> \<not> purgation caseAtDeath"
  shows "\<not> ((\<forall> x. admissible x \<longrightarrow> heaven x \<or> hell x \<or> fathers x \<or> children x \<or> purgation x))"
  using assms by blast

lemma diversity_in_degree_does_not_yield_diversity_of_receptacle_unless_the_assignment_distinguishes_every_degree:
  fixes one other :: "'e"
    and degree site :: "'e \<Rightarrow> nat"
  assumes "degree one \<noteq> degree other"
      "site one = site other"
  shows "\<not> ((\<forall> x y. degree x \<noteq> degree y \<longrightarrow> site x \<noteq> site y))"
  using assms by blast

lemma a_place_of_exceptional_punishment_need_not_be_its_assigned_receptacle:
  fixes earthlySite :: "'e"
    and occasionalPenalty designatedReceptacle :: "'e \<Rightarrow> bool"
  assumes "occasionalPenalty earthlySite \<and> \<not> designatedReceptacle earthlySite"
  shows "\<not> ((\<forall> p. occasionalPenalty p \<longrightarrow> designatedReceptacle p))"
  using assms by blast

lemma mixed_moral_histories_do_not_force_two_symmetric_intermediate_states_unless_the_terminal_goods_are_symmetric:
  fixes blessed penalized :: "'e"
    and excludesEveryOpposite :: "'e \<Rightarrow> bool"
  assumes "excludesEveryOpposite blessed \<and> \<not> excludesEveryOpposite penalized"
  shows "blessed \<noteq> penalized"
  using assms by auto

lemma lack_of_bodily_glory_and_lack_of_spiritual_glory_distinguish_different_conditions_only_if_they_affect_the_same_essential_reward:
  fixes beforeChrist afterChrist :: "'e"
    and hasEssentialReward hasBodilyGlory :: "'e \<Rightarrow> bool"
  assumes "hasEssentialReward afterChrist \<and> \<not> hasBodilyGlory afterChrist"
      "\<not> hasEssentialReward beforeChrist"
  shows "\<not> ((\<forall> p. \<not> hasBodilyGlory p \<longrightarrow> \<not> hasEssentialReward p)) \<and> beforeChrist \<noteq> afterChrist"
  using assms by auto

datatype reason_for_postmortem_state = FinalGood | PenaltyForActualFault | PenaltyForOriginalFault | DelayFromPersonalImpediment | DelayFromCommonNature
datatype receptacle_in_supplement = ParadiseInSupplement | HellInSupplement | ChildrensLimbus | PurgatoryInSupplement | FathersLimbus
fun assigned_receptacle :: "reason_for_postmortem_state \<Rightarrow> receptacle_in_supplement" where
 "assigned_receptacle FinalGood = ParadiseInSupplement" |
 "assigned_receptacle PenaltyForActualFault = HellInSupplement" |
 "assigned_receptacle PenaltyForOriginalFault = ChildrensLimbus" |
 "assigned_receptacle DelayFromPersonalImpediment = PurgatoryInSupplement" |
 "assigned_receptacle DelayFromCommonNature = FathersLimbus"
fun reason_for_assignment :: "receptacle_in_supplement \<Rightarrow> reason_for_postmortem_state" where
 "reason_for_assignment ParadiseInSupplement = FinalGood" |
 "reason_for_assignment HellInSupplement = PenaltyForActualFault" |
 "reason_for_assignment ChildrensLimbus = PenaltyForOriginalFault" |
 "reason_for_assignment PurgatoryInSupplement = DelayFromPersonalImpediment" |
 "reason_for_assignment FathersLimbus = DelayFromCommonNature"
lemma the_five_named_receptacles_are_exhausted_without_identifying_final_good_final_penalties_and_the_two_delays:
 "(\<forall>s. reason_for_assignment (assigned_receptacle s) = s) \<and> (\<forall>p. assigned_receptacle (reason_for_assignment p) = p)"
 by (intro conjI allI; rename_tac x; case_tac x; simp)

lemma one_positive_end_is_consistent_with_multiple_distinct_ways_of_missing_it:
  fixes one other good :: "'e"
    and misses :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "one \<noteq> other"
      "misses one good \<and> misses other good"
  shows "(\<exists> x y. x \<noteq> y \<and> misses x good \<and> misses y good)"
  using assms by blast

lemma a_shared_ability_to_merit_and_demerit_coexists_with_distinct_subsequent_outcomes:
  fixes one other :: "'e"
    and canMerit canDemerit :: "'e \<Rightarrow> bool"
    and outcome :: "'e \<Rightarrow> nat"
  assumes "(canMerit one \<and> canDemerit one) \<and> (canMerit other \<and> canDemerit other)"
      "outcome one \<noteq> outcome other"
  shows "(\<exists> x y. (canMerit x \<and> canDemerit x) \<and> (canMerit y \<and> canDemerit y) \<and> outcome x \<noteq> outcome y)"
  using assms by blast

lemma assignment_to_an_office_and_assignment_to_recompense_can_have_different_objects_for_the_same_spirit:
  fixes demon air fire :: "'e"
    and officeSite finalSite :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "officeSite demon air \<and> \<not> finalSite demon air"
      "finalSite demon fire"
  shows "air \<noteq> fire \<and> officeSite demon air"
  using assms by auto

lemma the_terrestrial_paradise_falls_outside_the_postmortem_inventory_by_its_wayfarer_condition:
  fixes terrestrial :: "'e"
    and wayfarerPlace placeOfRecompense :: "'e \<Rightarrow> bool"
  assumes "wayfarerPlace terrestrial"
      "(\<forall> p. wayfarerPlace p \<longrightarrow> \<not> placeOfRecompense p)"
  shows "\<not> placeOfRecompense terrestrial"
  using assms by blast

lemma the_ordinary_temporary_penalty_for_venial_sin_depends_on_associated_grace_in_the_sources_counterfactual:
  fixes hypothesized :: "'e"
    and hasGrace purgativeTemporaryPenalty :: "'e \<Rightarrow> bool"
  assumes "(\<forall> s. purgativeTemporaryPenalty s \<longrightarrow> hasGrace s)"
      "\<not> hasGrace hypothesized"
  shows "\<not> purgativeTemporaryPenalty hypothesized"
  using assms by blast

lemma equal_state_with_distinct_degrees_preserves_the_receptacle_when_the_assignment_factors_through_state:
  fixes first second :: "'e"
    and state degree :: "'e \<Rightarrow> nat"
    and assigned :: "nat \<Rightarrow> nat"
  assumes "state first = state second"
      "degree first \<noteq> degree second"
  shows "assigned (state first) = assigned (state second) \<and> degree first \<noteq> degree second"
  using assms by simp

lemma an_earthly_site_of_exceptional_instruction_and_a_punishment_during_wayfaring_both_fall_outside_the_inventory_for_different_reasons:
  fixes unusual duringLife :: "'e"
    and ordinarilyDesignated afterDeath :: "'e \<Rightarrow> bool"
  assumes "(\<not> ordinarilyDesignated unusual \<and> afterDeath unusual) \<and> (ordinarilyDesignated duringLife \<longrightarrow> \<not> afterDeath duringLife)"
  shows "\<not> (ordinarilyDesignated unusual \<and> afterDeath unusual) \<and> \<not> (ordinarilyDesignated duringLife \<and> afterDeath duringLife)"
  using assms by blast

lemma mitigation_due_to_a_past_good_can_lower_a_penalty_without_eliminating_the_penal_state:
  fixes withoutMitigation withMitigation :: "nat"
  assumes "0 < withMitigation"
      "withMitigation < withoutMitigation"
  shows "0 < withoutMitigation \<and> withMitigation \<noteq> withoutMitigation"
  using assms by arith

lemma if_the_essential_reward_is_preserved_a_change_in_bodily_glory_does_not_change_the_assigned_site:
  fixes before after :: "'e"
    and essential :: "'e \<Rightarrow> nat"
    and place :: "nat \<Rightarrow> nat"
    and embodiedGlory :: "'e \<Rightarrow> bool"
  assumes "essential before = essential after"
      "\<not> embodiedGlory before \<and> embodiedGlory after"
  shows "place (essential before) = place (essential after) \<and> before \<noteq> after"
  using assms by auto

end
