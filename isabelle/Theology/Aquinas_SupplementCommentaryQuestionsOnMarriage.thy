theory Aquinas_SupplementCommentaryQuestionsOnMarriage
  imports Aquinas_SupplementLimitsAndRequests
begin

lemma a_common_ritual_predicate_does_not_imply_an_identical_moral_classification_unless_it_is_the_only_relevant_condition:
  fixes first second :: "'e"
    and rituallyUnclean permitted :: "'e \<Rightarrow> bool"
  assumes "rituallyUnclean first \<and> rituallyUnclean second"
      "permitted first"
      "(\<forall> x y. rituallyUnclean x \<longrightarrow> rituallyUnclean y \<longrightarrow> permitted x \<longrightarrow> permitted y)"
  shows "permitted second"
  using assms by blast

lemma the_objectors_inference_from_a_graver_condition_assumes_the_ruling_depends_only_on_its_assessed_severity:
  fixes leprosy otherCondition :: "'e"
    and attributedSeverity :: "'e \<Rightarrow> nat"
    and permitted :: "'e \<Rightarrow> bool"
  assumes "attributedSeverity otherCondition < attributedSeverity leprosy"
      "permitted leprosy"
      "(\<forall> x y. attributedSeverity x < attributedSeverity y \<longrightarrow> permitted y \<longrightarrow> permitted x)"
  shows "permitted otherCondition"
  using assms by blast

lemma the_objection_from_sterility_depends_on_treating_present_infertility_as_certain_for_the_whole_relevant_period:
  fixes person :: "'e"
    and noPossibilityOfConception allegedGroundCanApply :: "'e \<Rightarrow> bool"
  assumes "noPossibilityOfConception person"
      "(\<forall> x. noPossibilityOfConception x \<longrightarrow> \<not> allegedGroundCanApply x)"
  shows "\<not> allegedGroundCanApply person"
  using assms by blast

lemma the_appeal_to_repetition_in_leviticus_yields_a_literal_reading_only_with_augustines_interpretive_principle:
  fixes prohibition :: "'e"
    and restated literalApplication :: "'e \<Rightarrow> bool"
  assumes "restated prohibition"
      "(\<forall> x. restated x \<longrightarrow> literalApplication x)"
  shows "literalApplication prohibition"
  using assms by blast

lemma the_claim_about_future_children_is_an_additional_premise_of_the_commentary_on_isaiah:
  fixes isaiah gloss :: "'e"
    and usesImage assertsPhysicalCause :: "'e \<Rightarrow> bool"
  assumes "usesImage isaiah"
      "assertsPhysicalCause gloss"
      "\<not> assertsPhysicalCause isaiah"
  shows "((\<exists> x. usesImage x \<and> \<not> assertsPhysicalCause x)) \<and> ((\<exists> x. assertsPhysicalCause x))"
  using assms by blast

lemma differences_in_duration_and_the_sources_assessment_of_fertility_block_a_transfer_based_on_ritual_classification_alone:
  fixes maleCase ordinaryCycle :: "'e"
    and persistent deemedFertile :: "'e \<Rightarrow> bool"
  assumes "persistent maleCase \<and> \<not> persistent ordinaryCycle"
      "\<not> deemedFertile maleCase \<and> deemedFertile ordinaryCycle"
  shows "maleCase \<noteq> ordinaryCycle \<and> \<not> ((\<forall> x. persistent x \<longrightarrow> deemedFertile x))"
  using assms by auto

lemma variation_over_time_invalidates_the_inference_from_present_infertility_to_permanent_infertility:
  fixes person :: "'e"
    and atEarlierTime atLaterTime :: "'e \<Rightarrow> bool"
  assumes "\<not> atEarlierTime person"
      "atLaterTime person"
  shows "\<not> ((\<forall> x. \<not> atEarlierTime x \<longrightarrow> \<not> atLaterTime x))"
  using assms by blast

lemma a_common_penal_description_in_leviticus_applies_equally_only_if_both_parties_in_the_case_satisfy_its_conditions:
  fixes first second :: "'e"
    and withinVoluntaryCase liableUnderAncientRule :: "'e \<Rightarrow> bool"
  assumes "withinVoluntaryCase first \<and> withinVoluntaryCase second"
      "(\<forall> x. withinVoluntaryCase x \<longrightarrow> liableUnderAncientRule x)"
  shows "liableUnderAncientRule first \<and> liableUnderAncientRule second"
  using assms by blast

lemma the_pauline_principle_about_assent_applies_through_an_actual_act_of_will:
  fixes person :: "'e"
    and assentsToWrong sharesBlame :: "'e \<Rightarrow> bool"
  assumes "assentsToWrong person"
      "(\<forall> x. assentsToWrong x \<longrightarrow> sharesBlame x)"
  shows "sharesBlame person"
  using assms by blast

lemma a_precaution_justified_by_an_anticipated_harm_presupposes_an_assessment_of_the_alternative:
  fixes proposed alternative :: "'e"
    and attributedDanger :: "'e \<Rightarrow> nat"
  assumes "attributedDanger alternative < attributedDanger proposed"
  shows "\<not> attributedDanger proposed \<le> attributedDanger alternative"
  using assms by arith

lemma the_conclusion_assigned_to_first_corinthians_requires_a_reading_about_the_scope_of_the_marital_claim:
  fixes specificCase :: "'e"
    and coveredBySourceReading allegedHistoricalDuty :: "'e \<Rightarrow> bool"
  assumes "coveredBySourceReading specificCase"
      "(\<forall> x. coveredBySourceReading x \<longrightarrow> allegedHistoricalDuty x)"
  shows "allegedHistoricalDuty specificCase"
  using assms by blast

lemma a_possibility_in_the_contrarys_argument_is_weaker_than_a_necessary_future_outcome:
  fixes situation :: "'e"
    and possibleFault certainFault :: "'e \<Rightarrow> bool"
  assumes "possibleFault situation"
      "\<not> certainFault situation"
  shows "\<not> ((\<forall> x. possibleFault x \<longrightarrow> certainFault x))"
  using assms by blast

lemma where_either_party_did_not_will_the_act_the_two_parties_do_not_both_fulfil_the_replys_voluntariness_condition:
  fixes first second :: "'e"
    and willinglyConsents :: "'e \<Rightarrow> bool"
  assumes "\<not> willinglyConsents second"
  shows "\<not> (willinglyConsents first \<and> willinglyConsents second)"
  using assms by blast

lemma an_unwilling_person_does_not_assent_to_anothers_wrong_merely_by_undergoing_it:
  fixes person :: "'e"
    and assents wills :: "'e \<Rightarrow> bool"
  assumes "\<not> wills person"
      "(\<forall> x. assents x \<longrightarrow> wills x)"
  shows "\<not> assents person"
  using assms by blast

lemma reversing_the_order_of_the_two_foreseen_dangers_reverses_the_ground_of_the_analogy:
  fixes first alternative :: "'e"
    and estimatedDanger :: "'e \<Rightarrow> nat"
  assumes "estimatedDanger first < estimatedDanger alternative"
  shows "\<not> estimatedDanger alternative < estimatedDanger first"
  using assms by arith

lemma a_contingent_future_child_and_a_certain_present_personal_danger_do_not_have_the_same_epistemic_status:
  fixes personalRisk futureChildRisk :: "'e"
    and certainInThisCase :: "'e \<Rightarrow> bool"
  assumes "certainInThisCase personalRisk"
      "\<not> certainInThisCase futureChildRisk"
  shows "personalRisk \<noteq> futureChildRisk"
  using assms by auto

end
