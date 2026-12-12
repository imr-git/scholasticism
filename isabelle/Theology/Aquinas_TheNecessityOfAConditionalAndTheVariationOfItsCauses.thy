theory Aquinas_TheNecessityOfAConditionalAndTheVariationOfItsCauses
  imports Aquinas_ThePlanInTheMindAndTheOrderAmongItsInstruments
begin

lemma the_different_positions_of_a_turning_ring_can_have_the_same_center:
  fixes first second :: "'time"
    and center ring :: "'point"
    and position :: "'point \<Rightarrow> 'time \<Rightarrow> 'place"
  assumes "position center first = position center second"
    "position ring first \<noteq> position ring second"
  shows "(position center first = position center second \<and> position ring first \<noteq> position ring second \<and> ring \<noteq> center) \<and> \<not> (\<forall> x. position x first \<noteq> position x second)"
  using assms by metis

lemma what_moves_with_a_bearer_can_change_position_while_its_ordering_relation_is_preserved:
  fixes before after :: "'time"
    and carrier carried :: "'time \<Rightarrow> 'place"
    and arranged :: "'time \<Rightarrow> bool"
  assumes "\<forall> t. carried t = carrier t"
    "carrier before \<noteq> carrier after"
    "arranged before \<and> arranged after"
  shows "(carried before \<noteq> carried after \<and> arranged before \<and> arranged after) \<and> \<not> (carried before \<noteq> carried after \<longrightarrow> \<not> arranged after)"
  using assms by metis

lemma the_necessity_of_the_outcome_in_every_foreknown_case_would_require_foreknowledge_of_that_outcome_in_every_case_to_yield_absolute_necessity:
  fixes otherwise :: "'course"
    and known occurs :: "'course \<Rightarrow> bool"
  assumes "\<forall> w. known w \<longrightarrow> occurs w"
    "\<not> occurs otherwise"
  shows "((\<forall> w. known w) \<longrightarrow> (\<forall> w. occurs w)) \<and> \<not> (\<forall> w. known w)"
  using necessity_in_augustines_conditional_would_reach_each_salvation_absolutely_only_if_its_antecedent_were_also_necessary[where wills=known and saved=occurs, OF assms(1)] assms(2) by blast

lemma boethiuss_unbroken_execution_rules_out_a_discrepancy_between_the_providential_plan_and_what_its_execution_produces:
  fixes first second :: "'time"
    and plan result :: "'time \<Rightarrow> 'effect"
  assumes "\<forall> t. result t = plan t"
    "plan first = plan second"
  shows "result first = result second \<and> \<not> (result first \<noteq> result second \<and> plan first = plan second)"
  using assms by metis

lemma the_preservation_of_an_infallible_conditional_and_a_contingent_alternative_excludes_both_a_failed_plan_and_the_absolute_necessity_of_its_outcome:
  fixes actual other :: "'course"
    and foreknown occurs :: "'course \<Rightarrow> bool"
  assumes "\<forall> w. foreknown w \<longrightarrow> occurs w"
    "foreknown actual"
    "\<not> occurs other"
  shows "(occurs actual \<and> \<not> (\<forall> w. occurs w) \<and> \<not> foreknown other) \<and> \<not> (\<exists> w. foreknown w \<and> \<not> occurs w)"
  using infallible_foreknowledge_imposes_only_conditional_necessity[where actual=actual and alternative=other and foreknown=foreknown and occurs=occurs, OF assms] assms(1) by blast

lemma a_rite_that_could_avert_a_prediction_under_an_unchanged_configuration_would_refute_an_infallible_prediction_from_that_configuration:
  fixes ordinary ritual :: "'course"
    and forecast performed happens :: "'course \<Rightarrow> bool"
  assumes "forecast ordinary \<and> forecast ritual"
    "happens ordinary"
    "performed ritual"
    "\<forall> w. performed w \<longrightarrow> \<not> happens w"
  shows "(happens ordinary \<and> \<not> happens ritual \<and> ordinary \<noteq> ritual) \<and> \<not> (\<forall> w. forecast w \<longrightarrow> happens w)"
  using assms by metis

lemma a_stable_rule_of_prediction_can_have_different_results_in_distinct_cases_when_the_cases_differ_in_what_is_predicted:
  fixes first second :: "'course"
    and predicted occurs :: "'course \<Rightarrow> bool"
  assumes "\<forall> w. predicted w \<longleftrightarrow> occurs w"
    "predicted first"
    "\<not> predicted second"
  shows "(occurs first \<and> \<not> occurs second \<and> first \<noteq> second) \<and> (\<forall> w. predicted w \<longrightarrow> occurs w)"
  using assms by metis

end
