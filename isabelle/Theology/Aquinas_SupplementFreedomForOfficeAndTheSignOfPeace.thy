theory Aquinas_SupplementFreedomForOfficeAndTheSignOfPeace
  imports Aquinas_SupplementDisputedConditionsForOrders
begin

lemma compatibility_of_bodily_subjection_with_a_spiritual_power_does_not_ensure_freedom_to_exercise_it:
  fixes candidate :: "'e"
    and underBodilyObligation spiritualCapacity freeForDuties :: "'e \<Rightarrow> bool"
  assumes "underBodilyObligation candidate \<and> spiritualCapacity candidate"
      "\<not> freeForDuties candidate"
  shows "\<not> ((\<forall> x. spiritualCapacity x \<longrightarrow> freeForDuties x))"
  using assms by blast

lemma an_occasion_for_humility_would_require_promotion_only_if_no_source_of_humility_could_impede_exercise:
  fixes condition :: "'e"
    and canOccasionHumility barsPromotion :: "'e \<Rightarrow> bool"
  assumes "canOccasionHumility condition"
      "(\<forall> x. canOccasionHumility x \<longrightarrow> \<not> barsPromotion x)"
  shows "\<not> barsPromotion condition"
  using assms by blast

lemma an_extraordinary_act_of_charity_does_not_generalize_without_a_rule_transferring_the_example:
  fixes paulinus ordinaryCandidate :: "'e"
    and approvedInCase permittedPromotion :: "'e \<Rightarrow> bool"
  assumes "approvedInCase paulinus"
      "(\<forall> x y. approvedInCase x \<longrightarrow> permittedPromotion y)"
  shows "permittedPromotion ordinaryCandidate"
  using assms by blast

lemma the_argument_from_greater_subjection_requires_the_same_standard_of_sacramental_signification:
  fixes first second :: "'e"
    and moreSubjection :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and excludedBySign :: "'e \<Rightarrow> bool"
  assumes "excludedBySign first"
      "moreSubjection second first"
      "(\<forall> x y. moreSubjection x y \<longrightarrow> excludedBySign y \<longrightarrow> excludedBySign x)"
  shows "excludedBySign second"
  using assms by blast

lemma an_existing_claim_on_bodily_service_may_prevent_full_exercise_without_deciding_sacramental_reception:
  fixes candidate :: "'e"
    and obligatedElsewhere canMeetBoth ableToExercise :: "'e \<Rightarrow> bool"
  assumes "obligatedElsewhere candidate \<and> \<not> canMeetBoth candidate"
      "(\<forall> x. obligatedElsewhere x \<longrightarrow> ableToExercise x \<longrightarrow> canMeetBoth x)"
  shows "\<not> ableToExercise candidate"
  using assms by blast

lemma a_spiritual_office_can_include_outward_duties_whose_performance_is_materially_impeded:
  fixes candidate :: "'e"
    and freeForTasks canExerciseOrder hasSpiritualPower :: "'e \<Rightarrow> bool"
  assumes "hasSpiritualPower candidate"
      "\<not> freeForTasks candidate"
      "(\<forall> x. canExerciseOrder x \<longrightarrow> freeForTasks x)"
  shows "hasSpiritualPower candidate \<and> \<not> canExerciseOrder candidate"
  using assms by blast

lemma there_can_be_an_occasion_of_humility_unaccompanied_by_the_impediment_to_exercise:
  fixes conditionOne conditionTwo :: "'e"
    and occasionsHumility impedesOffice :: "'e \<Rightarrow> bool"
  assumes "occasionsHumility conditionOne \<and> impedesOffice conditionOne"
      "occasionsHumility conditionTwo \<and> \<not> impedesOffice conditionTwo"
  shows "((\<exists> x. occasionsHumility x \<and> impedesOffice x)) \<and> ((\<exists> x. occasionsHumility x \<and> \<not> impedesOffice x))"
  using assms by blast

lemma a_charitable_exception_with_a_special_outcome_does_not_establish_a_rule_for_ordinary_cases:
  fixes paulinus ordinary :: "'e"
    and groundsOfExceptionalAct canInvokeSameGround :: "'e \<Rightarrow> bool"
  assumes "groundsOfExceptionalAct paulinus"
      "\<not> groundsOfExceptionalAct ordinary"
      "(\<forall> x. canInvokeSameGround x \<longrightarrow> groundsOfExceptionalAct x)"
  shows "groundsOfExceptionalAct paulinus \<and> \<not> canInvokeSameGround ordinary"
  using assms by blast

lemma institutional_subjection_fails_the_historical_comparison_if_the_claimed_sign_requires_a_natural_relation:
  fixes servitude :: "'e"
    and naturalInTheText signifiesByNature :: "'e \<Rightarrow> bool"
  assumes "\<not> naturalInTheText servitude"
      "(\<forall> x. signifiesByNature x \<longrightarrow> naturalInTheText x)"
  shows "\<not> signifiesByNature servitude"
  using assms by blast

lemma the_reported_double_restitution_depends_on_knowledge_in_the_unauthorized_historical_case:
  fixes caseAtHand :: "'e"
    and ownerUnaware officialsKnew :: "'e \<Rightarrow> bool"
    and assessed payment :: "'e \<Rightarrow> nat"
  assumes "ownerUnaware caseAtHand \<and> officialsKnew caseAtHand"
      "(\<forall> x. ownerUnaware x \<longrightarrow> officialsKnew x \<longrightarrow> payment x = 2 * assessed x)"
  shows "payment caseAtHand = assessed caseAtHand + assessed caseAtHand"
  using assms by simp

lemma the_levitical_example_transfers_to_christian_ministry_only_if_the_two_laws_use_the_same_sign_of_consecration:
  fixes oldLaw newLaw :: "'e"
    and compatibleWithOffice :: "'e \<Rightarrow> bool"
  assumes "compatibleWithOffice oldLaw"
      "(\<forall> x y. compatibleWithOffice x \<longrightarrow> compatibleWithOffice y)"
  shows "compatibleWithOffice newLaw"
  using assms by blast

lemma a_just_official_action_fails_to_exclude_irregularity_unless_every_irregularity_is_a_penalty_for_fault:
  fixes act :: "'e"
    and justAct culpable createsIrregularity :: "'e \<Rightarrow> bool"
  assumes "justAct act"
      "(\<forall> x. justAct x \<longrightarrow> \<not> culpable x)"
      "(\<forall> x. createsIrregularity x \<longrightarrow> culpable x)"
  shows "\<not> createsIrregularity act"
  using assms by blast

lemma absence_of_fault_prevents_a_penalty_for_fault_without_settling_a_distinct_question_about_ritual_fitness:
  fixes event :: "'e"
    and culpable penaltyDue :: "'e \<Rightarrow> bool"
  assumes "\<not> culpable event"
      "(\<forall> x. penaltyDue x \<longrightarrow> culpable x)"
  shows "\<not> penaltyDue event"
  using assms by blast

lemma the_cited_canonical_practice_supplies_a_historical_disciplinary_premise:
  fixes caseAtHand :: "'e"
    and coveredByCitedRule barredByPrecept :: "'e \<Rightarrow> bool"
  assumes "coveredByCitedRule caseAtHand"
      "(\<forall> x. coveredByCitedRule x \<longrightarrow> barredByPrecept x)"
  shows "barredByPrecept caseAtHand"
  using assms by blast

lemma a_rule_for_the_levitical_minister_does_not_follow_for_the_new_minister_when_the_relation_to_penal_bloodshed_changes:
  fixes oldLaw newLaw :: "'e"
    and usesPenaltyOfBlood :: "'e \<Rightarrow> bool"
  assumes "usesPenaltyOfBlood oldLaw"
      "\<not> usesPenaltyOfBlood newLaw"
  shows "\<not> ((\<forall> x y. usesPenaltyOfBlood x \<longrightarrow> usesPenaltyOfBlood y))"
  using assms by blast

lemma an_irregularity_grounded_in_ritual_fitness_can_attach_to_a_case_without_moral_blame:
  fixes judge :: "'e"
    and culpable historicallyIrregular :: "'e \<Rightarrow> bool"
  assumes "historicallyIrregular judge \<and> \<not> culpable judge"
  shows "\<not> ((\<forall> x. historicallyIrregular x \<longrightarrow> culpable x))"
  using assms by blast

lemma an_unintended_death_with_no_unlawful_act_or_negligence_falls_outside_the_articles_imputation_rule:
  fixes event :: "'e"
    and unknowingDeath unlawfulAct negligence imputableOnThisGround :: "'e \<Rightarrow> bool"
  assumes "unknowingDeath event \<and> \<not> unlawfulAct event \<and> \<not> negligence event"
      "(\<forall> x. unknowingDeath x \<longrightarrow> imputableOnThisGround x \<longrightarrow> unlawfulAct x \<or> negligence x)"
  shows "\<not> imputableOnThisGround event"
  using assms by blast

end
