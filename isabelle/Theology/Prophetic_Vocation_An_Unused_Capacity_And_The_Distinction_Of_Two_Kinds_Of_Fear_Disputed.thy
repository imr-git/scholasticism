theory Prophetic_Vocation_An_Unused_Capacity_And_The_Distinction_Of_Two_Kinds_Of_Fear_Disputed
  imports Moral_Venial_Effects The_Ends_Of_Capital_Vices_And_Gregorys_Seven_Daughters_Of_Vainglory_Disputed
begin

lemma aristotles_denial_of_badness_would_exclude_fault_only_if_both_claims_used_the_same_sense_of_bad:
  fixes underAristotlesSense blameworthy sinful :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> underAristotlesSense person"
    "\<forall> p. blameworthy p \<longrightarrow> underAristotlesSense p"
    "\<forall> p. sinful p \<longrightarrow> blameworthy p"
  shows "\<not> sinful person"
  using assms by blast

lemma worthiness_of_great_goods_would_exclude_every_fault_only_under_a_rule_that_possessing_virtue_excludes_every_sin:
  fixes worthy virtuous freeOfFault :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "worthy person"
    "\<forall> p. worthy p \<longrightarrow> virtuous p"
    "\<forall> p. virtuous p \<longrightarrow> freeOfFault p"
  shows "freeOfFault person"
  using assms by blast

lemma a_low_estimate_of_one_capacity_excludes_pride_only_if_pride_must_exalt_that_very_capacity:
  fixes underestimatesOwnCapacity sourcedInPride sinful :: "'a \<Rightarrow> bool"
    and withdrawal :: "'a"
  assumes "underestimatesOwnCapacity withdrawal"
    "\<forall> a. underestimatesOwnCapacity a \<longrightarrow> \<not> sourcedInPride a"
    "\<forall> a. sinful a \<longrightarrow> sourcedInPride a"
  shows "\<not> sinful withdrawal"
  using assms by blast

lemma the_humble_hesitation_of_moses_or_jeremiah_challenges_a_rule_calling_every_initial_refusal_sinful:
  fixes initiallyDeclines culpable :: "'p \<Rightarrow> bool"
    and prophet :: "'p"
  assumes "initiallyDeclines prophet"
    "\<not> culpable prophet"
  shows "\<not> (\<forall> p. initiallyDeclines p \<longrightarrow> culpable p)"
  using assms by blast

lemma pauls_warning_against_discouraging_children_identifies_a_defect_in_the_moral_life_under_the_contrarys_norm:
  fixes toBeAvoidedInMorals fault :: "'d \<Rightarrow> bool"
    and smallnessOfSoul :: "'d"
  assumes "toBeAvoidedInMorals smallnessOfSoul"
    "\<forall> d. toBeAvoidedInMorals d \<longrightarrow> fault d"
  shows "fault smallnessOfSoul"
  using assms by blast

lemma an_omission_can_deprive_a_neighbor_of_help_without_being_a_direct_injury:
  fixes omitsAvailableHelp neighborMissesBenefit directlyInjures :: "'a \<Rightarrow> bool"
    and refusal :: "'a"
  assumes "omitsAvailableHelp refusal"
    "\<forall> a. omitsAvailableHelp a \<longrightarrow> neighborMissesBenefit a"
    "\<not> directlyInjures refusal"
  shows "\<exists> a. neighborMissesBenefit a \<and> \<not> directlyInjures a"
  using assms by blast

lemma an_omission_can_impede_the_exercise_of_a_habit_while_its_venial_character_allows_the_habit_to_remain:
  fixes venial impedesUse preservesHabit properStain :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "venial omission"
    "\<forall> a. venial a \<longrightarrow> impedesUse a \<and> preservesHabit a"
    "\<forall> a. properStain a \<longrightarrow> \<not> preservesHabit a"
  shows "impedesUse omission \<and> \<not> properStain omission"
  by (rule venial_disorder_impedes_use_while_preserving_habitual_splendor[where a=omission and venial=venial and impedesUse=impedesUse and preservesHabit=preservesHabit and properStain=properStain]) (use assms in auto)+

lemma a_person_may_underrate_a_real_ability_while_overrating_the_authority_of_their_judgment_about_it: "\<exists>(estimate::nat) (capacity::nat) (claimed_authority::nat) (due_authority::nat). estimate < capacity \<and> due_authority < claimed_authority"
  by (rule exI[of _ 1], rule exI[of _ 4], rule exI[of _ 3], rule exI[of _ 1], simp)

lemma the_prophets_sense_of_personal_insufficiency_is_consistent_with_fitness_for_an_office_received_with_divine_assistance:
  fixes unassisted aided called fitting :: "'g \<Rightarrow> bool"
    and office :: "'g"
  assumes "\<not> unassisted office"
    "aided office"
    "called office"
    "\<forall> g. aided g \<longrightarrow> called g \<longrightarrow> fitting g"
  shows "\<exists> g. fitting g \<and> \<not> unassisted g"
  by (rule a_work_unattainable_by_unaided_power_can_be_a_fitting_object_when_fitting_help_is_available[where work=office and withinHumanPower=unassisted and attainableWithDivineHelp=aided and promised=called and fittingObject=fitting]) (use assms in auto)+

lemma ignorance_of_oneself_identifies_an_intellectual_feature_without_settling_the_proper_object_of_the_withdrawal:
  fixes ignorantOfCapacity defectiveJudgment opposedToMagnanimity :: "'a \<Rightarrow> bool"
    and withdrawal :: "'a"
  assumes "ignorantOfCapacity withdrawal"
    "\<forall> a. ignorantOfCapacity a \<longrightarrow> defectiveJudgment a"
    "\<forall> a. defectiveJudgment a \<longrightarrow> \<not> opposedToMagnanimity a"
  shows "\<not> opposedToMagnanimity withdrawal"
  using assms by blast

lemma the_unused_talent_gives_an_omission_of_work_for_which_the_servant_received_a_capacity:
  fixes suited fearfullyAbandoned realizesDue :: "'a \<Rightarrow> bool"
    and task :: "'a"
  assumes "suited task"
    "fearfullyAbandoned task"
    "\<forall> a. fearfullyAbandoned a \<longrightarrow> \<not> realizesDue a"
  shows "\<exists> a. suited a \<and> \<not> realizesDue a"
  by (rule refusing_a_fitting_work_can_fall_short_of_ones_capacity[where task=task and suitedToCapacity=suited and fearfullyAbandoned=fearfullyAbandoned and realizesDueWork=realizesDue]) (use assms in auto)+

lemma the_reference_to_fear_in_isaiah_does_not_exclude_a_distinct_formal_opposition_to_magnanimity:
  fixes declinesFittingWork fearfulOrigin againstMagnanimity relatedToFear :: "'v \<Rightarrow> bool"
    and disposition :: "'v"
  assumes "declinesFittingWork disposition"
    "fearfulOrigin disposition"
    "\<forall> v. declinesFittingWork v \<longrightarrow> againstMagnanimity v"
    "\<forall> v. fearfulOrigin v \<longrightarrow> relatedToFear v"
  shows "againstMagnanimity disposition \<and> relatedToFear disposition"
  by (rule a_direct_defect_in_a_virtues_matter_is_compatible_with_another_defect_in_its_causes[where vice=disposition and defectiveInMatter=declinesFittingWork and causedByPride=fearfulOrigin and directlyOpposesFortitude=againstMagnanimity and opposedToHumilityByCause=relatedToFear]) (use assms in auto)+

lemma sirachs_severe_description_of_presumption_conflicts_with_a_comparison_of_species_only_if_the_two_measures_coincide:
  fixes greaterBySpecies greaterOverall :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and withdrawal presumption :: "'v"
  assumes "greaterBySpecies withdrawal presumption"
    "\<forall> a b. greaterBySpecies a b \<longrightarrow> greaterOverall a b"
    "\<not> greaterOverall withdrawal presumption"
  shows "False"
  using assms by blast

lemma smallness_and_greatness_of_soul_yield_an_opposition_when_they_concern_the_same_due_undertaking:
  fixes withdraws willing magnanimous :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "withdraws response"
    "\<forall> a. withdraws a \<longrightarrow> \<not> willing a"
    "\<forall> a. magnanimous a \<longrightarrow> willing a"
  shows "\<not> magnanimous response"
  by (rule withdrawal_from_a_deserved_great_act_opposes_magnanimity_by_object[where response=response and withdrawsFromDueGreatWork=withdraws and willingForDueGreatWork=willing and magnanimous=magnanimous]) (use assms in auto)+

lemma ignorance_from_reluctance_to_examine_one_capacity_can_occur_without_a_general_defect_of_intelligence:
  fixes neglectsToConsider mistakenAboutCapacity lacksIntelligence :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "neglectsToConsider response"
    "\<forall> a. neglectsToConsider a \<longrightarrow> mistakenAboutCapacity a"
    "\<not> lacksIntelligence response"
  shows "\<not> (\<forall> a. mistakenAboutCapacity a \<longrightarrow> lacksIntelligence a)"
  using assms by blast

lemma the_slothful_effect_of_withdrawal_can_coexist_with_its_direct_opposition_by_object:
  fixes declinesFittingWork leavesWorkUndone againstMagnanimity :: "'a \<Rightarrow> bool"
    and refusal :: "'a"
  assumes "declinesFittingWork refusal"
    "leavesWorkUndone refusal"
    "\<forall> a. declinesFittingWork a \<longrightarrow> againstMagnanimity a"
  shows "againstMagnanimity refusal \<and> leavesWorkUndone refusal"
  by (rule an_injurious_effect_can_coexist_with_a_distinct_formal_defect_in_daring_itself[where rashAct=refusal and exceedsDaring=declinesFittingWork and harmsAnother=leavesWorkUndone and againstFortitude=againstMagnanimity]) (use assms in auto)+

lemma fear_of_failing_at_an_undertaking_need_not_be_fear_of_death_and_an_injury_can_precede_both_anger_and_discouragement:
  fixes fearsFailure fearsDeath precedesAnger precedesDiscouragement :: "'a \<Rightarrow> bool"
    and response injury :: "'a"
  assumes "fearsFailure response"
    "\<not> fearsDeath response"
    "precedesAnger injury"
    "precedesDiscouragement injury"
  shows "\<not> (\<forall> a. fearsFailure a \<longrightarrow> fearsDeath a) \<and> (\<exists> a. precedesAnger a \<and> precedesDiscouragement a)"
  using assms by blast

lemma a_comparison_by_withdrawal_from_good_can_reverse_a_comparison_by_the_pride_of_the_faults_origin: "\<exists>(withdrawal_kind::nat) (presumption_kind::nat) (withdrawal_cause::nat) (presumption_cause::nat). presumption_kind < withdrawal_kind \<and> withdrawal_cause < presumption_cause"
  by (rule exI[of _ 2], rule exI[of _ 1], rule exI[of _ 1], rule exI[of _ 2], simp)

end
