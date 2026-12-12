theory Aquinas_SupplementCapacityAndEvidence
  imports Aquinas_SupplementAdoptiveHouseholdRelations
begin

lemma a_marriage_in_which_the_act_is_freely_foregone_is_a_counterexample_to_requiring_actual_performance_at_formation:
  fixes abstinentMarriage :: "'e"
    and valid actuallyPerforms :: "'e \<Rightarrow> bool"
  assumes "valid abstinentMarriage \<and> \<not> actuallyPerforms abstinentMarriage"
  shows "\<not> ((\<forall> m. valid m \<longrightarrow> actuallyPerforms m))"
  using assms by blast

lemma the_symmetry_argument_between_heat_and_cold_requires_equal_impeding_effects_of_the_two_causes:
  fixes excessiveHeat cold :: "'e"
    and preventsAct isNamedImpediment :: "'e \<Rightarrow> bool"
  assumes "preventsAct excessiveHeat \<and> preventsAct cold"
      "\<not> isNamedImpediment excessiveHeat"
      "(\<forall> x y. preventsAct x \<longrightarrow> preventsAct y \<longrightarrow> isNamedImpediment y \<longrightarrow> isNamedImpediment x)"
  shows "\<not> isNamedImpediment cold"
  using assms by blast

lemma the_older_persons_example_rejects_an_unqualified_bar_based_on_the_authors_humoral_description:
  fixes older :: "'e"
    and calledCold mayMarry :: "'e \<Rightarrow> bool"
  assumes "calledCold older \<and> mayMarry older"
  shows "\<not> ((\<forall> x. calledCold x \<longrightarrow> \<not> mayMarry x))"
  using assms by blast

lemma a_known_factual_limitation_accepted_in_a_true_contract_refutes_automatic_invalidation_on_that_ground:
  fixes union :: "'e"
    and factuallyUnable valid :: "'e \<Rightarrow> bool"
  assumes "factuallyUnable union \<and> valid union"
  shows "\<not> ((\<forall> x. factuallyUnable x \<longrightarrow> \<not> valid x))"
  using assms by blast

lemma a_subject_capable_in_one_case_and_incapable_in_another_would_refute_a_universal_thesis_about_that_subject:
  fixes first second :: "'e"
    and canPerformWith :: "'e \<Rightarrow> bool"
  assumes "\<not> canPerformWith first \<and> canPerformWith second"
  shows "\<not> ((\<forall> p. \<not> canPerformWith p)) \<and> \<not> ((\<forall> p. canPerformWith p))"
  using assms by blast

lemma a_comparison_of_temperature_between_the_sexes_can_transfer_marital_incapacity_only_on_an_identical_threshold:
  fixes person comparison :: "'e"
    and meetsThermalCondition mayMarry :: "'e \<Rightarrow> bool"
  assumes "meetsThermalCondition person \<and> meetsThermalCondition comparison"
      "mayMarry comparison"
      "(\<forall> x y. meetsThermalCondition x \<longrightarrow> meetsThermalCondition y \<longrightarrow> mayMarry y \<longrightarrow> mayMarry x)"
  shows "mayMarry person"
  using assms by blast

lemma the_historical_decretal_treats_the_relevant_inability_as_a_ground_for_a_negative_capacity_judgment:
  fixes person :: "'e"
    and cannotGivePromisedPerformance fitToContract :: "'e \<Rightarrow> bool"
  assumes "cannotGivePromisedPerformance person"
      "(\<forall> x. cannotGivePromisedPerformance x \<longrightarrow> \<not> fitToContract x)"
  shows "\<not> fitToContract person"
  using assms by blast

lemma a_valid_undertaking_to_deliver_a_specific_performance_requires_that_performance_to_be_possible:
  fixes person :: "'e"
    and ableToPerform effectivelyUndertakes :: "'e \<Rightarrow> bool"
  assumes "\<not> ableToPerform person"
      "(\<forall> x. effectivelyUndertakes x \<longrightarrow> ableToPerform x)"
  shows "\<not> effectivelyUndertakes person"
  using assms by blast

datatype judicial_state_after_capacity_inquiry =
 NoSeparationOnThisEvidence | SeparatedOnPresumption | FirstReinstatedLaterUnionSetAside
definition capacity_judgment_at_review :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> judicial_state_after_capacity_inquiry" where
 "capacity_judgment_at_review elapsed sincere unconsummated disproof =
  (if 3 \<le> elapsed \<and> sincere \<and> unconsummated then
    (if disproof then FirstReinstatedLaterUnionSetAside else SeparatedOnPresumption)
   else NoSeparationOnThisEvidence)"
lemma a_later_counterexample_can_reverse_the_three_year_presumption_and_restore_the_first_marriage_in_the_historical_procedure:
 "capacity_judgment_at_review 2 True True False = NoSeparationOnThisEvidence \<and>
  capacity_judgment_at_review 3 False True False = NoSeparationOnThisEvidence \<and>
  capacity_judgment_at_review 3 True True False = SeparatedOnPresumption \<and>
  (\<forall>years. 3 \<le> years \<longrightarrow> capacity_judgment_at_review years True True True = FirstReinstatedLaterUnionSetAside)"
 by (simp add: capacity_judgment_at_review_def)

lemma a_present_capacity_can_be_conveyed_without_its_present_exercise:
  fixes spouses :: "'e"
    and hasCapacity exercises givesConsent owesRight :: "'e \<Rightarrow> bool"
  assumes "hasCapacity spouses \<and> \<not> exercises spouses"
      "givesConsent spouses"
      "(\<forall> x. givesConsent x \<longrightarrow> hasCapacity x \<longrightarrow> owesRight x)"
  shows "owesRight spouses \<and> \<not> exercises spouses"
  using assms by blast

lemma a_less_frequent_cause_is_not_exempt_from_the_historical_presumption_when_the_same_evidential_condition_holds:
  fixes years :: "nat"
    and consideredPersistent :: "nat \<Rightarrow> bool"
  assumes "3 \<le> years"
      "(\<forall> t. 3 \<le> t \<longrightarrow> consideredPersistent t)"
  shows "consideredPersistent years"
  using assms by blast

lemma lack_of_procreative_capacity_does_not_logically_remove_the_distinct_other_capacity_in_the_case_of_older_spouses:
  fixes person :: "'e"
    and capableOfGeneration capableOfMaritalAct :: "'e \<Rightarrow> bool"
  assumes "\<not> capableOfGeneration person \<and> capableOfMaritalAct person"
  shows "\<not> ((\<forall> x. capableOfMaritalAct x \<longrightarrow> capableOfGeneration x))"
  using assms by blast

datatype capacity_defect_in_contract = LegalInability | FactualInability
fun contract_stands_on_this_ground :: "capacity_defect_in_contract \<Rightarrow> bool \<Rightarrow> bool" where
 "contract_stands_on_this_ground LegalInability known = False" |
 "contract_stands_on_this_ground FactualInability known = known"
lemma known_and_unknown_factual_incapacity_differ_while_the_texts_legal_incapacity_bars_in_both_cases:
 "(\<forall>known. \<not> contract_stands_on_this_ground LegalInability known) \<and>
 contract_stands_on_this_ground FactualInability True \<and> \<not> contract_stands_on_this_ground FactualInability False"
 by simp

lemma a_genuinely_pair_specific_difference_excludes_an_unrestricted_natural_incapacity_as_the_source_defines_it:
  fixes first second :: "'e"
    and canPerformWith :: "'e \<Rightarrow> bool"
    and permanentUnconditionalDefect :: "bool"
  assumes "\<not> canPerformWith first \<and> canPerformWith second"
      "permanentUnconditionalDefect \<longrightarrow> (\<forall> p. \<not> canPerformWith p)"
  shows "\<not> permanentUnconditionalDefect"
  using assms by blast

lemma the_same_marital_criterion_can_apply_to_different_bodily_conditions_as_classified_in_the_historical_source:
  fixes first second :: "'e"
    and enduringInability judgedOnThisGround :: "'e \<Rightarrow> bool"
  assumes "enduringInability first \<and> enduringInability second"
      "(\<forall> x. enduringInability x \<longrightarrow> judgedOnThisGround x)"
  shows "judgedOnThisGround first \<and> judgedOnThisGround second"
  using assms by blast

end
