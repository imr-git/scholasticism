theory Aquinas_SupplementEnduringCareAndException
  imports Aquinas_SupplementScopeOfOrdination
begin

lemma absence_of_uniform_public_enforcement_would_exclude_a_natural_norm_only_if_every_law_fully_enforced_it:
  fixes norm :: "'e"
    and everywhereEnacted naturallyDirected :: "'e \<Rightarrow> bool"
  assumes "\<not> everywhereEnacted norm"
      "(\<forall> x. naturallyDirected x \<longrightarrow> everywhereEnacted x)"
  shows "\<not> naturallyDirected norm"
  using assms by blast

lemma a_ground_in_sacramental_signification_does_not_exclude_an_independent_ground_in_the_good_of_children:
  fixes rule :: "'e"
    and groundedInSign groundedInCare :: "'e \<Rightarrow> bool"
  assumes "groundedInSign rule \<and> groundedInCare rule"
  shows "\<not> ((\<forall> x. groundedInSign x \<longrightarrow> \<not> groundedInCare x))"
  using assms by blast

lemma completion_of_early_instruction_is_sufficient_for_ending_the_whole_obligation_only_if_it_exhausts_the_interests_of_offspring:
  fixes household :: "'e"
    and instructionComplete lifelongProvisionComplete :: "'e \<Rightarrow> bool"
  assumes "instructionComplete household"
      "\<not> lifelongProvisionComplete household"
  shows "\<not> ((\<forall> x. instructionComplete x \<longrightarrow> lifelongProvisionComplete x))"
  using assms by blast

lemma a_particular_pair_that_does_not_have_children_is_not_by_itself_a_counterexample_to_a_rule_justified_for_the_common_good:
  fixes pair :: "'e"
    and benefitsThisPair servesCommonGood :: "'e \<Rightarrow> bool"
  assumes "\<not> benefitsThisPair pair"
      "servesCommonGood pair"
  shows "\<not> ((\<forall> x. servesCommonGood x \<longrightarrow> benefitsThisPair x))"
  using assms by blast

lemma the_appeal_to_original_institution_supplies_a_natural_norm_only_under_a_premise_linking_that_institution_to_natural_right:
  fixes rule :: "'e"
    and originalInstitution naturalPrescription :: "'e \<Rightarrow> bool"
  assumes "originalInstitution rule"
      "(\<forall> x. originalInstitution x \<longrightarrow> naturalPrescription x)"
  shows "naturalPrescription rule"
  using assms by blast

lemma a_general_duty_not_to_oppose_god_applies_through_the_further_premise_identifying_the_union_as_gods_act:
  fixes separation :: "'e"
    and undoesDivineJoining contraryToDivineAct forbiddenByNaturalLaw :: "'e \<Rightarrow> bool"
  assumes "undoesDivineJoining separation"
      "(\<forall> x. undoesDivineJoining x \<longrightarrow> contraryToDivineAct x)"
      "(\<forall> x. contraryToDivineAct x \<longrightarrow> forbiddenByNaturalLaw x)"
  shows "forbiddenByNaturalLaw separation"
  using assms by blast

lemma a_law_that_tolerates_some_departures_from_the_natural_norm_can_fail_to_enforce_a_rule_that_still_has_natural_status:
  fixes rule :: "'e"
    and naturallyDirected enforcedUnderEveryCode :: "'e \<Rightarrow> bool"
  assumes "naturallyDirected rule \<and> \<not> enforcedUnderEveryCode rule"
  shows "\<not> ((\<forall> x. naturallyDirected x \<longrightarrow> enforcedUnderEveryCode x))"
  using assms by blast

lemma direct_opposition_to_a_sign_and_consequent_opposition_to_another_good_supply_two_reasons_for_the_same_rule:
  fixes separation :: "'e"
    and contradictsSign frustratesProvision :: "'e \<Rightarrow> bool"
  assumes "contradictsSign separation"
      "frustratesProvision separation"
  shows "((\<exists> x. contradictsSign x \<and> frustratesProvision x)) \<and> frustratesProvision separation"
  using assms by blast

lemma inheritance_and_later_provision_can_extend_beyond_the_age_at_which_instruction_is_completed:
  fixes maturity laterProvision :: "nat"
  assumes "maturity < laterProvision"
  shows "(\<exists> t. maturity < t \<and> t \<le> laterProvision)"
  using assms by auto

lemma a_rule_assessed_by_a_common_good_need_not_maximize_every_particular_opportunity_for_generation:
  fixes rule :: "'e"
    and promotesCommonGood promotesEachIndividualOpportunity :: "'e \<Rightarrow> bool"
  assumes "promotesCommonGood rule \<and> \<not> promotesEachIndividualOpportunity rule"
  shows "\<not> ((\<forall> x. promotesCommonGood x \<longrightarrow> promotesEachIndividualOpportunity x))"
  using assms by blast

lemma the_objection_to_dispensation_needs_to_show_that_the_specific_injury_falls_under_a_primary_precept:
  fixes caseAtIssue :: "'e"
    and injuresSomeGoodOfChild injuresPrimaryGood ordinarilyDispensable :: "'e \<Rightarrow> bool"
  assumes "injuresSomeGoodOfChild caseAtIssue"
      "(\<forall> x. injuresSomeGoodOfChild x \<longrightarrow> injuresPrimaryGood x)"
      "(\<forall> x. injuresPrimaryGood x \<longrightarrow> \<not> ordinarilyDispensable x)"
  shows "\<not> ordinarilyDispensable caseAtIssue"
  using assms by blast

lemma nonpermanence_alone_does_not_show_that_a_short_temporary_arrangement_and_a_lasting_union_subsequently_ended_have_identical_duration:
  fixes childhood brief lasting :: "nat"
  assumes "brief < childhood"
      "childhood \<le> lasting"
  shows "brief < lasting"
  using assms by arith

lemma equal_human_capacity_for_an_exception_does_not_remove_a_change_in_the_kind_of_institution_to_which_the_rule_belongs:
  fixes earlier later :: "'e"
    and humanCapacity :: "'e \<Rightarrow> nat"
    and principalSacramentalSign :: "'e \<Rightarrow> bool"
  assumes "humanCapacity earlier = humanCapacity later"
      "\<not> principalSacramentalSign earlier \<and> principalSacramentalSign later"
  shows "humanCapacity earlier = humanCapacity later \<and> earlier \<noteq> later"
  using assms by auto

lemma the_case_of_hagar_provides_the_contrarys_instance_only_if_the_earlier_union_is_understood_as_marital:
  fixes hagar :: "'e"
    and maritalRelation divinelyDirectedDeparture :: "'e \<Rightarrow> bool"
  assumes "maritalRelation hagar"
      "divinelyDirectedDeparture hagar"
  shows "(\<exists> p. maritalRelation p \<and> divinelyDirectedDeparture p)"
  using assms by blast

datatype source_of_exceptional_permission = LowerCircumstances | SingularDivineSign
fun exceptional_scope_in_article :: "natural_precept_assessment \<Rightarrow> source_of_exceptional_permission \<Rightarrow> bool" where
 "exceptional_scope_in_article NoPreceptObstruction s = False" |
 "exceptional_scope_in_article DerivedPrecept s = True" |
 "exceptional_scope_in_article PrimaryPrecept SingularDivineSign = True" |
 "exceptional_scope_in_article PrimaryPrecept LowerCircumstances = False"
lemma ordinary_exceptions_to_derived_rules_and_the_sources_claim_of_a_singular_divine_sign_have_different_scopes:
 "(exceptional_scope_in_article p LowerCircumstances \<longleftrightarrow> p = DerivedPrecept) \<and>
  (exceptional_scope_in_article p SingularDivineSign \<longleftrightarrow> p \<noteq> NoPreceptObstruction)"
 by (cases p) auto

lemma the_primary_work_of_childhood_care_and_a_later_transfer_of_inheritance_can_have_distinct_ends_in_time:
  fixes maturity inheritance :: "nat"
  assumes "maturity < inheritance"
  shows "\<not> inheritance \<le> maturity"
  using assms by arith

lemma a_reference_to_the_exceptional_command_in_hosea_does_not_supply_an_ordinary_exception_to_a_primary_precept:
 "\<not> exceptional_scope_in_article PrimaryPrecept LowerCircumstances \<and> exceptional_scope_in_article PrimaryPrecept SingularDivineSign"
 by simp

lemma indissolubility_can_belong_to_different_levels_under_a_natural_end_and_under_the_churchs_revealed_sacramental_sign:
  fixes union :: "'e"
    and secondaryNaturalGround primarySignGround :: "'e \<Rightarrow> bool"
  assumes "secondaryNaturalGround union"
      "primarySignGround union"
  shows "(\<exists> x. secondaryNaturalGround x \<and> primarySignGround x)"
  using assms by blast

end
