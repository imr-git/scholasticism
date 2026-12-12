theory Aquinas_SupplementForgottenFaults
  imports Aquinas_SupplementConfessionEffects
begin

lemma a_later_obligation_to_disclose_would_preclude_previous_pardon_only_if_pardon_exhausted_the_purpose_of_disclosure:
  fixes recalled :: "'e"
    and previouslyForgiven stillNeedsDisclosure :: "'e \<Rightarrow> bool"
  assumes "stillNeedsDisclosure recalled"
      "(\<forall> x. previouslyForgiven x \<longrightarrow> \<not> stillNeedsDisclosure x)"
  shows "\<not> previouslyForgiven recalled"
  using assms by blast

lemma certainty_of_a_clear_conscience_would_yield_certainty_of_pardon_only_under_a_further_epistemic_rule:
  fixes penitent :: "'e"
    and knowsNoSpecificFault knowsJustified :: "'e \<Rightarrow> bool"
  assumes "knowsNoSpecificFault penitent"
      "(\<forall> x. knowsNoSpecificFault x \<longrightarrow> knowsJustified x)"
      "\<not> knowsJustified penitent"
  shows "False"
  using assms by blast

lemma the_objection_from_negligence_requires_forgiveness_under_a_general_disclosure_to_be_a_benefit_of_forgetting:
  fixes omitted :: "'e"
    and neglected profitsFromNegligence generallyRemitted :: "'e \<Rightarrow> bool"
  assumes "neglected omitted"
      "(\<forall> x. neglected x \<longrightarrow> \<not> profitsFromNegligence x)"
      "(\<forall> x. generallyRemitted x \<longrightarrow> profitsFromNegligence x)"
  shows "\<not> generallyRemitted omitted"
  using assms by blast

lemma an_analogy_between_forgotten_facts_and_ignorance_of_law_requires_the_same_effect_on_sincerity:
  fixes forgotten unrecognizedWrong :: "'e"
    and generalConfessionEffective :: "'e \<Rightarrow> bool"
  assumes "\<not> generalConfessionEffective unrecognizedWrong"
      "generalConfessionEffective forgotten \<longrightarrow> generalConfessionEffective unrecognizedWrong"
  shows "\<not> generalConfessionEffective forgotten"
  using assms by blast

lemma a_person_disclosing_all_that_is_known_meets_a_requirement_limited_to_present_capacity:
  fixes person :: "'e"
    and fault :: "'f"
    and knows avows :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and noPossibleDisclosureOmitted :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. knows person x \<longrightarrow> avows person x)"
      "(\<forall> y. ((\<forall> x. knows y x \<longrightarrow> avows y x)) \<longrightarrow> noPossibleDisclosureOmitted y)"
      "\<not> knows person fault"
  shows "noPossibleDisclosureOmitted person \<and> \<not> knows person fault"
  using assms by blast

lemma nondeceptive_ignorance_of_a_fact_does_not_supply_the_obstacle_of_fiction:
  fixes penitent :: "'e"
    and forgottenFact sincereAsToDisclosure receivesPardon :: "'e \<Rightarrow> bool"
  assumes "forgottenFact penitent"
      "(\<forall> x. forgottenFact x \<longrightarrow> sincereAsToDisclosure x)"
      "(\<forall> x. sincereAsToDisclosure x \<longrightarrow> receivesPardon x)"
  shows "receivesPardon penitent"
  using assms by blast

lemma a_fault_already_absolved_can_still_require_particular_assessment_for_satisfaction:
  fixes recalled :: "'e"
    and absolved individuallyAssessed mustSupplyMissingAccount :: "'e \<Rightarrow> bool"
  assumes "absolved recalled"
      "\<not> individuallyAssessed recalled"
      "(\<forall> x. absolved x \<longrightarrow> \<not> individuallyAssessed x \<longrightarrow> mustSupplyMissingAccount x)"
  shows "absolved recalled \<and> mustSupplyMissingAccount recalled"
  using assms by blast

lemma lack_of_certain_knowledge_of_contrition_blocks_a_proposed_certainty_of_remission:
  fixes person :: "'e"
    and knowsTrueContrition knowsPardonWithCertainty canConjecture :: "'e \<Rightarrow> bool"
  assumes "\<not> knowsTrueContrition person"
      "(\<forall> x. knowsPardonWithCertainty x \<longrightarrow> knowsTrueContrition x)"
      "canConjecture person"
  shows "\<not> knowsPardonWithCertainty person \<and> canConjecture person"
  using assms by blast

lemma a_diminished_effect_and_a_renewed_obligation_block_the_supposed_gain_from_forgetting:
  fixes actualBenefit fullerBenefit :: "nat"
    and laterDisclosureOwed :: "bool"
  assumes "actualBenefit < fullerBenefit"
      "laterDisclosureOwed"
  shows "actualBenefit \<noteq> fullerBenefit \<and> laterDisclosureOwed"
  using assms by auto

lemma ignorance_of_a_particular_fact_can_excuse_concealment_without_excusing_a_culpable_ignorance_of_law:
  fixes forgottenCase culpableLegalIgnorance :: "'e"
    and excusesAppearanceOfFiction :: "'e \<Rightarrow> bool"
  assumes "excusesAppearanceOfFiction forgottenCase"
      "\<not> excusesAppearanceOfFiction culpableLegalIgnorance"
  shows "forgottenCase \<noteq> culpableLegalIgnorance"
  using assms by metis

end
