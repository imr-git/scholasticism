theory Aquinas_SupplementEligibilityForAnointing
  imports Aquinas_SupplementMinistersOfAnointing
begin

lemma spiritual_need_would_extend_anointing_to_a_physically_healthy_person_if_it_were_a_sufficient_condition:
  fixes healthy :: "'e"
    and bodilyWell needsSpiritualHealing eligible :: "'e \<Rightarrow> bool"
  assumes "bodilyWell healthy \<and> needsSpiritualHealing healthy"
      "(\<forall> x. needsSpiritualHealing x \<longrightarrow> eligible x)"
  shows "(\<exists> x. bodilyWell x \<and> eligible x)"
  using assms by blast

lemma a_physically_healthy_person_facing_death_tests_an_unrestricted_analogy_between_entry_and_departure:
  fixes prisoner :: "'e"
    and nearDeparture physicallyIll eligible :: "'e \<Rightarrow> bool"
  assumes "nearDeparture prisoner \<and> \<not> physicallyIll prisoner"
      "(\<forall> x. nearDeparture x \<longrightarrow> eligible x)"
  shows "(\<exists> x. eligible x \<and> \<not> physicallyIll x)"
  using assms by blast

lemma restricting_the_scope_of_jamess_instruction_to_its_stated_subject_restricts_the_rite_to_the_sick:
  fixes person :: "'e"
    and eligible addressed sick :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. eligible x \<longrightarrow> addressed x)"
      "(\<forall> x. addressed x \<longrightarrow> sick x)"
      "eligible person"
  shows "sick person"
  using assms by blast

lemma fitness_for_a_sign_of_bodily_treatment_does_not_require_actual_bodily_recovery:
  fixes patient :: "'e"
    and fittingForTreatment receivedSign recovered :: "'e \<Rightarrow> bool"
  assumes "receivedSign patient"
      "(\<forall> x. receivedSign x \<longrightarrow> fittingForTreatment x)"
      "\<not> recovered patient"
  shows "fittingForTreatment patient \<and> \<not> recovered patient"
  using assms by blast

lemma the_entry_and_departure_analogy_preserves_recipients_capacity_for_the_outward_sign:
  fixes entrant departing :: "'e"
    and admittedToBaptism canBeWashed admittedToAnointing fitForTreatment :: "'e \<Rightarrow> bool"
  assumes "admittedToBaptism entrant"
      "(\<forall> x. admittedToBaptism x \<longrightarrow> canBeWashed x)"
      "(\<forall> x. admittedToAnointing x \<longrightarrow> fitForTreatment x)"
      "\<not> fitForTreatment departing"
  shows "canBeWashed entrant \<and> \<not> admittedToAnointing departing"
  using assms by blast

lemma an_unspecified_kind_of_sickness_gives_universal_administration_only_if_the_stage_is_also_unrestricted:
  fixes patient :: "'e"
    and sick namedInInstruction eligible :: "'e \<Rightarrow> bool"
  assumes "sick patient"
      "(\<forall> x. sick x \<longrightarrow> namedInInstruction x)"
      "(\<forall> x. namedInInstruction x \<longrightarrow> eligible x)"
  shows "eligible patient"
  using assms by blast

lemma the_greater_dignity_of_a_remedy_extends_its_range_only_under_a_monotonicity_assumption:
  fixes physical sacramental :: "'e"
    and patient :: "'f"
    and higher :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and indicated :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "higher sacramental physical"
      "indicated physical patient"
      "(\<forall> r s x. higher r s \<longrightarrow> indicated s x \<longrightarrow> indicated r x)"
  shows "indicated sacramental patient"
  using assms by blast

lemma a_sickness_without_danger_of_departure_blocks_the_inference_from_illness_alone:
  fixes person :: "'e"
    and sick inDanger eligible :: "'e \<Rightarrow> bool"
  assumes "sick person \<and> \<not> inDanger person"
      "(\<forall> x. eligible x \<longrightarrow> inDanger x)"
  shows "\<not> ((\<forall> x. sick x \<longrightarrow> eligible x))"
  using assms by blast

lemma eligibility_at_some_stage_of_a_kind_does_not_give_eligibility_at_every_stage_of_that_kind:
  fixes kind :: "'e"
    and mild severe :: "'f"
    and instanceOf :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and eligible :: "'f \<Rightarrow> bool"
  assumes "instanceOf mild kind \<and> instanceOf severe kind"
      "\<not> eligible mild \<and> eligible severe"
  shows "((\<exists> x. instanceOf x kind \<and> eligible x)) \<and> \<not> ((\<forall> x. instanceOf x kind \<longrightarrow> eligible x))"
  using assms by blast

lemma different_principal_ends_allow_a_single_sick_person_to_be_eligible_for_ordinary_treatment_alone:
  fixes patient :: "'e"
    and sick departing bodilyCare finalAnointing :: "'e \<Rightarrow> bool"
  assumes "sick patient \<and> \<not> departing patient"
      "(\<forall> x. sick x \<longrightarrow> bodilyCare x)"
      "(\<forall> x. finalAnointing x \<longrightarrow> departing x)"
  shows "bodilyCare patient \<and> \<not> finalAnointing patient"
  using assms by blast

lemma danger_from_an_illness_entails_eligibility_only_if_danger_suffices_for_this_particular_remedy:
  fixes recipient :: "'e"
    and endangered requiresAid eligibleForAnointing :: "'e \<Rightarrow> bool"
  assumes "endangered recipient"
      "(\<forall> x. endangered x \<longrightarrow> requiresAid x)"
      "(\<forall> x. requiresAid x \<longrightarrow> eligibleForAnointing x)"
  shows "eligibleForAnointing recipient"
  using assms by blast

lemma permission_for_baptism_is_insufficient_to_transfer_anointing_without_a_shared_condition_of_reception:
  fixes person :: "'e"
    and mayReceiveBaptism mayReceiveAnointing :: "'e \<Rightarrow> bool"
  assumes "mayReceiveBaptism person"
      "(\<forall> x. mayReceiveBaptism x \<longrightarrow> mayReceiveAnointing x)"
  shows "mayReceiveAnointing person"
  using assms by blast

lemma a_failure_of_recognition_at_a_given_time_defeats_a_permission_that_requires_recognition:
  fixes person :: "'e"
    and time :: "'f"
    and recognizes mayReceive :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<not> recognizes person time"
      "(\<forall> x t. mayReceive x t \<longrightarrow> recognizes x t)"
  shows "\<not> mayReceive person time"
  using assms by blast

lemma danger_can_persist_at_a_time_when_the_required_devout_reception_is_unavailable:
  fixes person :: "'e"
    and t :: "'f"
    and inDanger canReceiveDevoutly applicable :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "inDanger person t"
      "\<not> canReceiveDevoutly person t"
      "(\<forall> x y. applicable x y \<longrightarrow> canReceiveDevoutly x y)"
  shows "inDanger person t \<and> \<not> applicable person t"
  using assms by blast

lemma the_baptismal_exception_does_not_eliminate_the_free_act_required_by_anointing:
  fixes person :: "'e"
    and freeAct receivesBaptism canReceiveAnointing :: "'e \<Rightarrow> bool"
  assumes "receivesBaptism person \<and> \<not> freeAct person"
      "(\<forall> x. canReceiveAnointing x \<longrightarrow> freeAct x)"
  shows "receivesBaptism person \<and> \<not> canReceiveAnointing person"
  using assms by blast

lemma sharing_a_physical_illness_transfers_eligibility_only_if_that_illness_fully_determines_the_remedy:
  fixes child adult :: "'e"
    and illness :: "'f"
    and hasIllness :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and eligible :: "'e \<Rightarrow> bool"
  assumes "hasIllness child illness \<and> hasIllness adult illness"
      "eligible adult"
      "(\<forall> x y d. hasIllness x d \<longrightarrow> hasIllness y d \<longrightarrow> eligible y \<longrightarrow> eligible x)"
  shows "eligible child"
  using assms by blast

lemma residual_effects_of_original_sin_give_eligibility_only_if_they_suffice_without_further_personal_conditions:
  fixes child :: "'e"
    and hasOriginalRemnants eligible :: "'e \<Rightarrow> bool"
  assumes "hasOriginalRemnants child"
      "(\<forall> x. hasOriginalRemnants x \<longrightarrow> eligible x)"
  shows "eligible child"
  using assms by blast

lemma the_fit_between_a_prayer_for_personal_fault_and_the_recipient_limits_administration_in_the_historical_argument:
  fixes child :: "'e"
    and personalSenseFault fittingForm eligible :: "'e \<Rightarrow> bool"
  assumes "\<not> personalSenseFault child"
      "(\<forall> x. fittingForm x \<longrightarrow> personalSenseFault x)"
      "(\<forall> x. eligible x \<longrightarrow> fittingForm x)"
  shows "\<not> eligible child"
  using assms by blast

lemma a_shared_disease_description_does_not_establish_the_same_relation_to_the_personal_fault_targeted_here:
  fixes child adult :: "'e"
    and illness :: "'f"
    and hasIllness :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and residualPersonalFault :: "'e \<Rightarrow> bool"
  assumes "hasIllness child illness \<and> hasIllness adult illness"
      "\<not> residualPersonalFault child \<and> residualPersonalFault adult"
  shows "\<not> ((\<forall> x y d. hasIllness x d \<longrightarrow> hasIllness y d \<longrightarrow> (residualPersonalFault x \<longleftrightarrow> residualPersonalFault y)))"
  using assms by blast

lemma original_remnants_and_their_reinforcement_by_actual_sins_are_distinct_conditions:
  fixes child :: "'e"
    and originalRemnants reinforcedByActual specificallyTargeted :: "'e \<Rightarrow> bool"
  assumes "originalRemnants child \<and> \<not> reinforcedByActual child"
      "(\<forall> x. specificallyTargeted x \<longrightarrow> reinforcedByActual x)"
  shows "originalRemnants child \<and> \<not> specificallyTargeted child"
  using assms by blast

end
