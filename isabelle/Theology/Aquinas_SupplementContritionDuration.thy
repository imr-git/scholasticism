theory Aquinas_SupplementContritionDuration
  imports Aquinas_SupplementContritionIntensity
begin

lemma the_objection_transfers_the_cessation_of_shame_to_the_cessation_of_sorrow:
  fixes afterPardon :: "'e"
    and ashamed sorrowful :: "'e \<Rightarrow> bool"
  assumes "\<not> ashamed afterPardon"
      "(\<forall> t. sorrowful t \<longrightarrow> ashamed t)"
  shows "\<not> sorrowful afterPardon"
  using assms by blast

lemma the_analogy_with_fear_needs_charity_to_exclude_every_painful_affection:
  fixes contrition :: "'e"
    and painful excludedByPerfectCharity :: "'e \<Rightarrow> bool"
  assumes "painful contrition"
      "(\<forall> x. painful x \<longrightarrow> excludedByPerfectCharity x)"
  shows "excludedByPerfectCharity contrition"
  using assms by blast

lemma the_absence_of_the_listed_remnants_would_end_grief_if_they_exhausted_its_present_grounds:
  fixes forgiven :: "'e"
    and guilt debt disposition lossOfInnocence :: "'e \<Rightarrow> bool"
  assumes "\<not> guilt forgiven"
      "\<not> debt forgiven"
      "\<not> disposition forgiven"
      "(\<forall> x. lossOfInnocence x \<longrightarrow> guilt x \<or> debt x \<or> disposition x)"
  shows "\<not> lossOfInnocence forgiven"
  using assms by blast

lemma a_providentially_good_outcome_would_remove_regret_only_if_it_justified_the_occasional_evil:
  fixes fault :: "'e"
    and occasionOfGood deservesApproval remainsRegrettable :: "'e \<Rightarrow> bool"
  assumes "occasionOfGood fault"
      "(\<forall> x. occasionOfGood x \<longrightarrow> deservesApproval x)"
      "(\<forall> x. deservesApproval x \<longrightarrow> \<not> remainsRegrettable x)"
  shows "\<not> remainsRegrettable fault"
  using assms by blast

lemma the_finite_duration_of_satisfaction_alone_does_not_establish_a_shared_duration_for_all_parts:
  fixes completed :: "'e"
    and stillOwesSatisfaction stillRepudiates :: "'e \<Rightarrow> bool"
  assumes "\<not> stillOwesSatisfaction completed"
      "(\<forall> t. stillRepudiates t \<longrightarrow> stillOwesSatisfaction t)"
  shows "\<not> stillRepudiates completed"
  using assms by blast

lemma the_augustinian_sequence_links_retention_of_pardon_to_retention_of_penitential_sorrow:
  fixes retainsPardon retainsPenance retainsSorrow :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. \<not> retainsPenance x \<longrightarrow> \<not> retainsPardon x)"
      "(\<forall> x. \<not> retainsSorrow x \<longrightarrow> \<not> retainsPenance x)"
  shows "(\<forall> x. retainsPardon x \<longrightarrow> retainsSorrow x)"
  using assms by blast

lemma the_sapiential_warning_supports_continuing_concern_given_its_penitential_reading:
  fixes forgiven remainsWatchful retainsPenitentialConcern :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. forgiven x \<longrightarrow> remainsWatchful x)"
      "(\<forall> x. remainsWatchful x \<longrightarrow> retainsPenitentialConcern x)"
  shows "(\<forall> x. forgiven x \<longrightarrow> retainsPenitentialConcern x)"
  using assms by blast

lemma removing_present_disgrace_can_end_shame_without_removing_every_ground_for_sorrow:
  fixes penitent :: "'e"
    and stillDisgraced lastingHarm groundForShame groundForSorrow :: "'e \<Rightarrow> bool"
  assumes "\<not> stillDisgraced penitent"
      "lastingHarm penitent"
      "(\<forall> x. groundForShame x \<longrightarrow> stillDisgraced x)"
      "(\<forall> x. lastingHarm x \<longrightarrow> groundForSorrow x)"
  shows "\<not> groundForShame penitent \<and> groundForSorrow penitent"
  using assms by blast

lemma the_exclusion_of_servile_fear_does_not_extend_to_sorrow_arising_from_charity:
  fixes fear sorrow :: "'e"
    and opposedToCharity derivesFromCharity :: "'e \<Rightarrow> bool"
  assumes "opposedToCharity fear"
      "derivesFromCharity sorrow"
      "(\<forall> x. derivesFromCharity x \<longrightarrow> \<not> opposedToCharity x)"
  shows "opposedToCharity fear \<and> \<not> opposedToCharity sorrow"
  using assms by blast

lemma restored_grace_does_not_make_an_earlier_fall_never_have_occurred:
  fixes restored :: "'e"
    and hasGrace previouslyFell enjoysOriginalInnocence :: "'e \<Rightarrow> bool"
  assumes "hasGrace restored"
      "previouslyFell restored"
      "(\<forall> x. enjoysOriginalInnocence x \<longrightarrow> \<not> previouslyFell x)"
  shows "hasGrace restored \<and> \<not> enjoysOriginalInnocence restored"
  using assms by blast

lemma an_occasional_condition_and_the_provident_cause_of_good_need_not_receive_the_same_appraisal:
  fixes fault providence :: "'e"
    and growth :: "'f"
    and occasions produces :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and rightlyWelcomed :: "'e \<Rightarrow> bool"
  assumes "occasions fault growth"
      "produces providence growth"
      "\<not> rightlyWelcomed fault"
      "rightlyWelcomed providence"
  shows "(occasions fault growth \<and> \<not> rightlyWelcomed fault) \<and> (produces providence growth \<and> rightlyWelcomed providence)"
  using assms by blast

lemma completion_of_a_measured_task_can_leave_a_prior_commitment_in_force:
  fixes afterPayment :: "'e"
    and hasPaidAssessment owesMorePayment rejectsFault :: "'e \<Rightarrow> bool"
  assumes "hasPaidAssessment afterPayment"
      "(\<forall> t. hasPaidAssessment t \<longrightarrow> \<not> owesMorePayment t)"
      "rejectsFault afterPayment"
  shows "\<not> owesMorePayment afterPayment \<and> rejectsFault afterPayment"
  using assms by blast

lemma the_objection_to_continuing_sorrow_assumes_all_joy_to_be_incompatible_with_it:
  fixes occasion :: "'e"
    and shouldRejoice mayGrieve :: "'e \<Rightarrow> bool"
  assumes "shouldRejoice occasion"
      "(\<forall> t. shouldRejoice t \<longrightarrow> \<not> mayGrieve t)"
  shows "\<not> mayGrieve occasion"
  using assms by blast

lemma a_purely_instrumental_remedy_for_one_effect_would_cease_to_be_due_when_that_effect_is_secured:
  fixes afterFirstAct :: "'e"
    and stillNeedsRemission mustContinueGrieving :: "'e \<Rightarrow> bool"
  assumes "\<not> stillNeedsRemission afterFirstAct"
      "(\<forall> t. mustContinueGrieving t \<longrightarrow> stillNeedsRemission t)"
  shows "\<not> mustContinueGrieving afterFirstAct"
  using assms by blast

lemma bernards_mixed_image_limits_uninterrupted_affective_grief_under_the_objections_reading:
  fixes interval :: "'e"
    and unrelievedPassion meetsPastoralMeasure :: "'e \<Rightarrow> bool"
  assumes "unrelievedPassion interval"
      "(\<forall> x. meetsPastoralMeasure x \<longrightarrow> \<not> unrelievedPassion x)"
  shows "\<not> meetsPastoralMeasure interval"
  using assms by blast

lemma the_augustinian_counsel_can_cojoin_sorrow_and_joy_taken_in_that_sorrow:
  fixes act :: "'e"
    and grievesAtFault rejoicesAtRepentance :: "'e \<Rightarrow> bool"
  assumes "grievesAtFault act"
      "rejoicesAtRepentance act"
  shows "\<not> ((\<forall> x. grievesAtFault x \<longrightarrow> \<not> rejoicesAtRepentance x))"
  using assms by blast

lemma identifying_penitential_mourning_with_a_beatitude_supports_continuance_as_far_as_possible:
  fixes mourning :: "'e"
    and beatificAct worthContinuingWhenPossible :: "'e \<Rightarrow> bool"
  assumes "beatificAct mourning"
      "(\<forall> x. beatificAct x \<longrightarrow> worthContinuingWhenPossible x)"
  shows "worthContinuingWhenPossible mourning"
  using assms by blast

lemma a_joy_that_takes_the_penitential_act_as_its_object_can_coexist_with_the_act:
  fixes penitentAct :: "'e"
    and opposesWorldlyJoy objectOfJoyInGod :: "'e \<Rightarrow> bool"
  assumes "opposesWorldlyJoy penitentAct"
      "objectOfJoyInGod penitentAct"
  shows "(\<exists> x. opposesWorldlyJoy x \<and> objectOfJoyInGod x)"
  using assms by blast

lemma a_rule_for_worldly_or_sensitive_sadness_does_not_cover_every_rational_disapproval:
  fixes rationalAct :: "'e"
    and worldlySadness sensitivePassion disapprovalOfFault :: "'e \<Rightarrow> bool"
  assumes "disapprovalOfFault rationalAct"
      "\<not> worldlySadness rationalAct"
      "\<not> sensitivePassion rationalAct"
  shows "disapprovalOfFault rationalAct \<and> \<not> (worldlySadness rationalAct \<or> sensitivePassion rationalAct)"
  using assms by blast

lemma bernards_counsel_about_passion_does_not_by_itself_set_a_limit_for_every_rational_act:
  fixes rationalDispleasure :: "'e"
    and bodilyPassion directlyAddressed :: "'e \<Rightarrow> bool"
  assumes "\<not> bodilyPassion rationalDispleasure"
      "(\<forall> x. directlyAddressed x \<longrightarrow> bodilyPassion x)"
  shows "\<not> directlyAddressed rationalDispleasure"
  using assms by blast

lemma lasting_charity_would_entail_lasting_contrite_sorrow_under_an_unqualified_causal_rule:
  fixes blessed :: "'e"
    and retainsCharity sorrowsAtFault :: "'e \<Rightarrow> bool"
  assumes "retainsCharity blessed"
      "(\<forall> x. retainsCharity x \<longrightarrow> sorrowsAtFault x)"
  shows "sorrowsAtFault blessed"
  using assms by blast

lemma sorrow_at_purifying_penalty_can_support_sorrow_at_guilt_without_establishing_sacramental_efficacy:
  fixes soul :: "'e"
    and sorrowsAtPenalty sorrowsAtFault :: "'e \<Rightarrow> bool"
  assumes "sorrowsAtPenalty soul"
      "(\<forall> x. sorrowsAtPenalty x \<longrightarrow> sorrowsAtFault x)"
  shows "sorrowsAtFault soul"
  using assms by blast

lemma the_argument_from_satisfaction_uses_the_strict_sacramental_sense:
  fixes purifyingPenalty :: "'e"
    and satisfiesStrictly drawsEfficacyFromContrition :: "'e \<Rightarrow> bool"
  assumes "satisfiesStrictly purifyingPenalty"
      "(\<forall> x. satisfiesStrictly x \<longrightarrow> drawsEfficacyFromContrition x)"
  shows "drawsEfficacyFromContrition purifyingPenalty"
  using assms by blast

lemma a_constitutive_part_of_a_sacrament_in_exercise_requires_the_order_of_sacraments:
  fixes hereafter :: "'e"
    and sacramentalOrder strictSacramentalContrition :: "'e \<Rightarrow> bool"
  assumes "\<not> sacramentalOrder hereafter"
      "(\<forall> x. strictSacramentalContrition x \<longrightarrow> sacramentalOrder x)"
  shows "\<not> strictSacramentalContrition hereafter"
  using assms by blast

lemma absence_of_the_power_to_cancel_the_entire_debt_excludes_the_strong_claim_about_contrition:
  fixes soul :: "'e"
    and hasFullMeritoriousPower canClearAllDebt :: "'e \<Rightarrow> bool"
  assumes "\<not> canClearAllDebt soul"
      "(\<forall> x. hasFullMeritoriousPower x \<longrightarrow> canClearAllDebt x)"
  shows "\<not> hasFullMeritoriousPower soul"
  using assms by blast

lemma the_fullness_of_joy_blocks_sorrow_despite_the_persistence_of_charity:
  fixes blessed :: "'e"
    and inCharity capableOfSorrow hasContriteSorrow :: "'e \<Rightarrow> bool"
  assumes "inCharity blessed"
      "\<not> capableOfSorrow blessed"
      "(\<forall> x. hasContriteSorrow x \<longrightarrow> capableOfSorrow x)"
  shows "inCharity blessed \<and> \<not> hasContriteSorrow blessed"
  using assms by blast

lemma grace_formed_sorrow_can_lack_the_efficacy_of_contrition_in_its_full_sacramental_sense:
  fixes soul :: "'e"
    and sorrowsForFault hasSacramentalEfficacy contriteInStrictSense :: "'e \<Rightarrow> bool"
  assumes "sorrowsForFault soul"
      "\<not> hasSacramentalEfficacy soul"
      "(\<forall> x. contriteInStrictSense x \<longrightarrow> hasSacramentalEfficacy x)"
  shows "sorrowsForFault soul \<and> \<not> contriteInStrictSense soul"
  using assms by blast

lemma paying_a_penalty_in_the_broad_sense_does_not_require_a_new_meritorious_work:
  fixes payment :: "'e"
    and dischargesDebt newMeritoriousWork strictSatisfaction :: "'e \<Rightarrow> bool"
  assumes "dischargesDebt payment"
      "\<not> newMeritoriousWork payment"
      "(\<forall> x. strictSatisfaction x \<longrightarrow> newMeritoriousWork x)"
  shows "dischargesDebt payment \<and> \<not> strictSatisfaction payment"
  using assms by blast

end
