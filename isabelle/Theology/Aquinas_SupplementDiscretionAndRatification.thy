theory Aquinas_SupplementDiscretionAndRatification
  imports Aquinas_SupplementBetrothalAndConditions
begin

lemma a_third_partys_arrangement_dispenses_with_personal_discretion_only_if_it_already_binds_without_ratification:
  fixes child :: "'e"
    and arrangedByOthers bindingWithoutAssent :: "'e \<Rightarrow> bool"
  assumes "arrangedByOthers child"
      "(\<forall> x. arrangedByOthers x \<longrightarrow> bindingWithoutAssent x)"
  shows "bindingWithoutAssent child"
  using assms by blast

lemma accountability_for_a_present_act_entails_capacity_to_promise_only_if_the_two_have_the_same_requirement:
  fixes child :: "'e"
    and canAnswerForPresent canPledgeFuture :: "'e \<Rightarrow> bool"
  assumes "canAnswerForPresent child"
      "(\<forall> x. canAnswerForPresent x \<longrightarrow> canPledgeFuture x)"
  shows "canPledgeFuture child"
  using assms by blast

lemma different_marital_age_thresholds_require_different_betrothal_thresholds_only_if_they_track_the_same_capacity:
  fixes first second :: "'e"
    and ageForMarriage ageForBetrothal :: "'e \<Rightarrow> nat"
  assumes "ageForMarriage first \<noteq> ageForMarriage second"
      "(\<forall> x y. ageForBetrothal x = ageForBetrothal y \<longrightarrow> ageForMarriage x = ageForMarriage y)"
  shows "ageForBetrothal first \<noteq> ageForBetrothal second"
  using assms by blast

lemma an_expression_of_liking_is_enough_only_if_it_establishes_the_relevant_understanding_of_a_future_promise:
  fixes child :: "'e"
    and showsLiking understandsFuture capable :: "'e \<Rightarrow> bool"
  assumes "showsLiking child"
      "(\<forall> x. showsLiking x \<longrightarrow> understandsFuture x)"
      "(\<forall> x. understandsFuture x \<longrightarrow> capable x)"
  shows "capable child"
  using assms by blast

lemma the_elimination_argument_for_an_earlier_contract_requires_excluding_later_ratification_as_a_third_explanation:
  fixes earlierContract laterAct :: "'e"
    and sourceOfBinding :: "'e \<Rightarrow> bool"
  assumes "sourceOfBinding earlierContract \<or> sourceOfBinding laterAct"
      "\<not> sourceOfBinding laterAct"
  shows "sourceOfBinding earlierContract"
  using assms by blast

lemma one_persons_surplus_supplies_anothers_deficit_under_an_aggregate_test_of_capacity:
  fixes younger older :: "'e"
    and units :: "'e \<Rightarrow> nat"
    and requiredForJointTask :: "nat"
  assumes "units younger = 0"
      "requiredForJointTask \<le> units older"
  shows "requiredForJointTask \<le> units younger + units older"
  using assms by simp

lemma an_exception_near_an_age_threshold_transfers_to_a_different_contract_only_if_their_exception_rules_agree:
  fixes presentMarriage betrothal :: "'e"
    and nearThresholdAcceptable :: "'e \<Rightarrow> bool"
  assumes "nearThresholdAcceptable presentMarriage"
      "nearThresholdAcceptable presentMarriage \<longrightarrow> nearThresholdAcceptable betrothal"
  shows "nearThresholdAcceptable betrothal"
  using assms by blast

datatype historical_capacity_task = CapacityFuturePromise | CapacityLastingPersonal | CapacityOtherAffairs | CapacityProperty
fun historical_capacity_threshold :: "historical_capacity_task \<Rightarrow> nat" where
  "historical_capacity_threshold CapacityFuturePromise = 7" |
  "historical_capacity_threshold CapacityLastingPersonal = 14" |
  "historical_capacity_threshold CapacityOtherAffairs = 21" |
  "historical_capacity_threshold CapacityProperty = 25"
definition meets_historical_threshold :: "nat \<Rightarrow> historical_capacity_task \<Rightarrow> bool" where
  "meets_historical_threshold age task \<longleftrightarrow> historical_capacity_threshold task \<le> age"

lemma the_four_benchmarks_of_capacity_in_the_historical_scheme_distinguish_promise_personal_commitment_other_affairs_and_property:
  "(meets_historical_threshold age CapacityProperty \<longrightarrow> meets_historical_threshold age CapacityOtherAffairs) \<and>
   (meets_historical_threshold age CapacityOtherAffairs \<longrightarrow> meets_historical_threshold age CapacityLastingPersonal) \<and>
   (meets_historical_threshold age CapacityLastingPersonal \<longrightarrow> meets_historical_threshold age CapacityFuturePromise) \<and>
   (meets_historical_threshold 7 CapacityFuturePromise \<and> \<not> meets_historical_threshold 7 CapacityLastingPersonal)"
  unfolding meets_historical_threshold_def by auto

lemma the_objection_of_either_party_blocks_a_parental_arrangement_under_the_authors_ratification_rule:
  fixes leftParty rightParty :: "'e"
    and objectsAtMaturity :: "'e \<Rightarrow> bool"
    and effectiveRatification :: "bool"
  assumes "objectsAtMaturity leftParty \<or> objectsAtMaturity rightParty"
      "effectiveRatification \<longrightarrow> \<not> objectsAtMaturity leftParty \<and> \<not> objectsAtMaturity rightParty"
  shows "\<not> effectiveRatification"
  using assms by blast

lemma capacity_for_a_present_judgment_can_precede_the_threshold_for_undertaking_a_future_obligation:
  fixes child :: "'e"
    and judgmentLevel :: "'e \<Rightarrow> nat"
    and presentThreshold futureThreshold :: "nat"
  assumes "presentThreshold \<le> judgmentLevel child"
      "judgmentLevel child < futureThreshold"
  shows "presentThreshold \<le> judgmentLevel child \<and> \<not> futureThreshold \<le> judgmentLevel child"
  using assms by auto

lemma equal_thresholds_for_discretion_can_coexist_with_unequal_thresholds_for_a_compound_requirement:
  fixes first second :: "'e"
    and discretion bodilyThreshold :: "'e \<Rightarrow> nat"
  assumes "discretion first = discretion second"
      "bodilyThreshold first \<noteq> bodilyThreshold second"
      "discretion first \<le> bodilyThreshold first \<and> discretion second \<le> bodilyThreshold second"
  shows "discretion first = discretion second \<and> max (discretion first) (bodilyThreshold first) \<noteq> max (discretion second) (bodilyThreshold second)"
  using assms by (simp add: max_def)

lemma a_sign_of_liking_without_sufficient_judgment_is_a_counterexample_to_liking_as_a_test_of_capacity:
  fixes child :: "'e"
    and showsLiking sufficientJudgment capable :: "'e \<Rightarrow> bool"
  assumes "showsLiking child"
      "\<not> sufficientJudgment child"
      "(\<forall> x. capable x \<longrightarrow> sufficientJudgment x)"
  shows "\<not> ((\<forall> x. showsLiking x \<longrightarrow> capable x))"
  using assms by blast

lemma a_later_expression_can_ratify_an_earlier_promise_while_failing_to_constitute_the_present_marriage_it_aimed_at:
  fixes laterExpression :: "'e"
    and ratifiesEarlier makesPresentMarriage givesPriorPromiseForce :: "'e \<Rightarrow> bool"
  assumes "ratifiesEarlier laterExpression"
      "\<not> makesPresentMarriage laterExpression"
      "(\<forall> e. ratifiesEarlier e \<longrightarrow> givesPriorPromiseForce e)"
  shows "givesPriorPromiseForce laterExpression \<and> \<not> makesPresentMarriage laterExpression"
  using assms by blast

lemma a_requirement_on_both_participants_excludes_substitution_of_the_others_surplus_capacity:
  fixes first second :: "'e"
    and sufficient :: "'e \<Rightarrow> bool"
    and binding :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sufficient first \<and> \<not> sufficient second"
      "(\<forall> x y. binding x y \<longrightarrow> sufficient x \<and> sufficient y)"
  shows "sufficient first \<and> \<not> binding first second"
  using assms by blast

lemma different_individual_capacity_at_equal_distance_from_a_benchmark_precludes_a_purely_fixed_nearness_test:
  fixes first second :: "'e"
    and monthsShort :: "'e \<Rightarrow> nat"
    and developedDiscretion :: "'e \<Rightarrow> bool"
  assumes "monthsShort first = monthsShort second"
      "developedDiscretion first \<and> \<not> developedDiscretion second"
  shows "\<not> ((\<forall> x y. monthsShort x = monthsShort y \<longrightarrow> (developedDiscretion x \<longleftrightarrow> developedDiscretion y)))"
  using assms by blast

end
