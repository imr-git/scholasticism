theory Aquinas_SupplementDispensationAndPrecepts
  imports Aquinas_SupplementNaturalEndsAndPrintedReplies
begin

lemma a_rule_having_uniform_force_implies_an_identical_conclusion_in_every_period_only_if_its_application_is_unconditional:
  fixes former later :: "'e"
    and prohibited :: "'e \<Rightarrow> bool"
  assumes "prohibited later"
      "(\<forall> x y. prohibited x \<longrightarrow> prohibited y)"
  shows "prohibited former"
  using assms by blast

lemma the_dilemma_between_intrinsic_permission_and_dispensation_requires_an_independent_argument_against_each_disjunct:
  fixes caseAtIssue :: "'e"
    and intrinsicallyPermitted dispensed permissible :: "'e \<Rightarrow> bool"
  assumes "permissible caseAtIssue \<longrightarrow> intrinsicallyPermitted caseAtIssue \<or> dispensed caseAtIssue"
      "\<not> intrinsicallyPermitted caseAtIssue"
      "\<not> dispensed caseAtIssue"
  shows "\<not> permissible caseAtIssue"
  using assms by blast

lemma absence_of_a_written_grant_excludes_a_dispensation_only_if_every_valid_grant_must_be_written:
  fixes patriarch :: "'e"
    and writtenGrant dispensation :: "'e \<Rightarrow> bool"
  assumes "\<not> writtenGrant patriarch"
      "(\<forall> x. dispensation x \<longrightarrow> writtenGrant x)"
  shows "\<not> dispensation patriarch"
  using assms by blast

lemma an_earlier_grant_would_carry_over_only_if_the_condition_grounding_it_really_persisted_in_the_later_period:
  fixes old newTime :: "'e"
    and sameGround :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and grantApplies :: "'e \<Rightarrow> bool"
  assumes "grantApplies old"
      "sameGround old newTime"
      "(\<forall> x y. grantApplies x \<longrightarrow> sameGround x y \<longrightarrow> grantApplies y)"
  shows "grantApplies newTime"
  using assms by blast

lemma an_appeal_to_a_hierarchy_of_goods_depends_on_specifying_what_the_good_of_offspring_includes:
  fixes offspring fidelity :: "'e"
    and rankedValue :: "'e \<Rightarrow> nat"
    and mayDiscountInFavor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "rankedValue offspring < rankedValue fidelity"
      "(\<forall> x y. rankedValue x < rankedValue y \<longrightarrow> \<not> mayDiscountInFavor y x)"
  shows "\<not> mayDiscountInFavor fidelity offspring"
  using assms by blast

lemma treating_a_scriptural_statute_as_corrective_yields_the_claimed_permission_from_silence_only_with_a_further_premise_about_what_it_would_prohibit:
  fixes arrangement :: "'e"
    and transgression expresslyProhibited :: "'e \<Rightarrow> bool"
  assumes "\<not> expresslyProhibited arrangement"
      "(\<forall> x. transgression x \<longrightarrow> expresslyProhibited x)"
  shows "\<not> transgression arrangement"
  using assms by blast

lemma the_patriarchal_examples_establish_a_historical_instance_only_if_the_particular_practice_is_treated_as_approved:
  fixes jacob david :: "'e"
    and pluralHousehold acceptedInThisRespect :: "'e \<Rightarrow> bool"
  assumes "pluralHousehold jacob \<and> acceptedInThisRespect jacob"
      "pluralHousehold david \<and> acceptedInThisRespect david"
  shows "((\<exists> x. pluralHousehold x \<and> acceptedInThisRespect x)) \<and> pluralHousehold david"
  using assms by blast

fun permitted_as_exceptional_dispensation :: "natural_precept_assessment \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
 "permitted_as_exceptional_dispensation DerivedPrecept need grant = (need \<and> grant)" |
 "permitted_as_exceptional_dispensation _ _ _ = False"
lemma an_exception_to_a_derived_marital_precept_requires_both_the_relevant_situation_and_authorization_under_the_rule:
 "permitted_as_exceptional_dispensation assessment need grant \<longleftrightarrow> assessment = DerivedPrecept \<and> need \<and> grant"
 by (cases assessment) auto

lemma a_contingent_exception_is_compatible_with_a_disposition_which_normally_produces_the_expected_result:
  fixes ordinary exceptional :: "'e"
    and naturalDisposition ordinaryEffect :: "'e \<Rightarrow> bool"
  assumes "naturalDisposition ordinary \<and> naturalDisposition exceptional"
      "ordinaryEffect ordinary \<and> \<not> ordinaryEffect exceptional"
  shows "\<not> ((\<forall> x. naturalDisposition x \<longrightarrow> ordinaryEffect x)) \<and> ordinaryEffect ordinary"
  using assms by blast

lemma an_exception_outside_a_rules_ordinary_scope_does_not_contradict_what_the_rule_affirms_within_its_scope:
  fixes exceptionCase :: "'e"
    and withinOrdinaryScope subvertsRule :: "'e \<Rightarrow> bool"
  assumes "\<not> withinOrdinaryScope exceptionCase"
      "(\<forall> x. subvertsRule x \<longrightarrow> withinOrdinaryScope x)"
  shows "\<not> subvertsRule exceptionCase"
  using assms by blast

lemma a_grant_communicated_internally_is_consistent_with_the_absence_of_a_written_instrument:
  fixes grant :: "'e"
    and internallyCommunicated writtenLaw :: "'e \<Rightarrow> bool"
  assumes "internallyCommunicated grant \<and> \<not> writtenLaw grant"
  shows "\<not> ((\<forall> x. internallyCommunicated x \<longrightarrow> writtenLaw x))"
  using assms by blast

lemma a_change_from_descent_as_the_needed_means_of_propagation_to_preaching_across_peoples_defeats_the_premise_of_an_unchanged_need:
  fixes before after :: "'e"
    and relianceOnDescent universalSpiritualPropagation :: "'e \<Rightarrow> bool"
  assumes "relianceOnDescent before"
      "\<not> relianceOnDescent after \<and> universalSpiritualPropagation after"
  shows "before \<noteq> after \<and> universalSpiritualPropagation after"
  using assms by auto

lemma loss_of_the_sign_of_numerical_unity_does_not_exclude_a_distinct_signification_of_grades_in_either_state_of_the_church:
  fixes union :: "'e"
    and signifiesNumericalUnity signifiesGradesHere signifiesGradesInGlory :: "'e \<Rightarrow> bool"
  assumes "\<not> signifiesNumericalUnity union"
      "signifiesGradesHere union \<and> signifiesGradesInGlory union"
  shows "\<not> ((\<forall> x. \<not> signifiesNumericalUnity x \<longrightarrow> \<not> signifiesGradesInGlory x)) \<and> signifiesGradesHere union"
  using assms by blast

end
