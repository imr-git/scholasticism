theory Aquinas_SupplementBindingAndDiscretion
  imports Aquinas_SupplementKeysAndRemission
begin

lemma identifying_binding_with_aggravation_would_contradict_the_medicinal_purpose:
  fixes binding :: "'e"
    and aggravates medicinal sacramentalUse :: "'e \<Rightarrow> bool"
  assumes "aggravates binding"
      "(\<forall> x. aggravates x \<longrightarrow> \<not> medicinal x)"
      "(\<forall> x. sacramentalUse x \<longrightarrow> medicinal x)"
  shows "\<not> sacramentalUse binding"
  using assms by blast

lemma a_minister_cannot_bind_by_creating_anothers_fault_if_fault_requires_the_others_choice:
  fixes priest penitent :: "'e"
    and imposesFaultByOwnChoice bindsByImposingFault :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> imposesFaultByOwnChoice priest penitent"
      "(\<forall> x y. bindsByImposingFault x y \<longrightarrow> imposesFaultByOwnChoice x y)"
  shows "\<not> bindsByImposingFault priest penitent"
  using assms by blast

lemma a_power_derived_from_the_passion_cannot_have_a_wholly_foreign_effect_under_the_stated_derivation_rule:
  fixes binding :: "'e"
    and followsPassion effectOfKeys :: "'e \<Rightarrow> bool"
  assumes "\<not> followsPassion binding"
      "(\<forall> x. effectOfKeys x \<longrightarrow> followsPassion x)"
  shows "\<not> effectOfKeys binding"
  using assms by blast

lemma the_matthaean_commission_links_a_ministerial_binding_to_its_heavenly_correlate:
  fixes caseOfBinding :: "'e"
    and boundOnEarth boundInHeaven :: "'e \<Rightarrow> bool"
  assumes "boundOnEarth caseOfBinding"
      "(\<forall> x. boundOnEarth x \<longrightarrow> boundInHeaven x)"
  shows "(\<exists> x. boundOnEarth x \<and> boundInHeaven x)"
  using assms by blast

lemma the_rule_for_rational_powers_extends_loosing_to_its_opposite_under_the_contrarys_classification:
  fixes keys :: "'e"
    and rational mayLoose mayBind :: "'e \<Rightarrow> bool"
  assumes "rational keys"
      "mayLoose keys"
      "(\<forall> x. rational x \<longrightarrow> mayLoose x \<longrightarrow> mayBind x)"
  shows "mayBind keys"
  using assms by blast

lemma assigning_a_residual_penalty_to_remove_remaining_impurity_can_be_a_medicinal_act:
  fixes residual :: "'e"
    and assigned removesImpurity medicinal :: "'e \<Rightarrow> bool"
  assumes "assigned residual"
      "removesImpurity residual"
      "(\<forall> x. removesImpurity x \<longrightarrow> medicinal x)"
  shows "assigned residual \<and> medicinal residual"
  using assms by blast

lemma binding_to_a_penalty_can_be_exercised_without_imposing_a_fault:
  fixes minister :: "'e"
    and remedy :: "'f"
    and assigns bindsTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and producesFault :: "'e \<Rightarrow> bool"
  assumes "assigns minister remedy"
      "(\<forall> x p. assigns x p \<longrightarrow> bindsTo x p)"
      "\<not> producesFault minister"
  shows "bindsTo minister remedy \<and> \<not> producesFault minister"
  using assms determining_a_particular_penalty_differs_from_causing_guilt by metis

lemma conformity_to_the_passion_gives_a_ground_for_an_obligation_to_bear_a_penalty:
  fixes penalty :: "'e"
    and conformsToPassion requiredForConformity :: "'e \<Rightarrow> bool"
  assumes "conformsToPassion penalty"
      "(\<forall> x. conformsToPassion x \<longrightarrow> requiredForConformity x)"
  shows "(\<exists> x. requiredForConformity x)"
  using assms by blast

lemma a_canon_that_leaves_a_case_undetermined_proves_the_need_for_judgment_without_proving_that_any_choice_is_valid:
  fixes caseAtIssue :: "'e"
    and first second :: "'f"
    and permittedResponse :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "permittedResponse caseAtIssue first"
      "permittedResponse caseAtIssue second"
      "first \<noteq> second"
  shows "\<not> ((\<forall> x y. permittedResponse caseAtIssue x \<longrightarrow> permittedResponse caseAtIssue y \<longrightarrow> x = y))"
  using assms by blast

lemma praise_of_one_generous_remission_does_not_make_every_larger_remission_prudent:
  fixes stewardAct excessive :: "'e"
    and praised prudent :: "'e \<Rightarrow> bool"
    and amount :: "'e \<Rightarrow> nat"
  assumes "praised stewardAct"
      "amount stewardAct < amount excessive"
      "\<not> prudent excessive"
  shows "\<not> ((\<forall> x y. praised x \<longrightarrow> amount x < amount y \<longrightarrow> prudent y))"
  using assms by blast

lemma christs_mitigation_transfers_to_a_vicar_only_if_the_vicar_has_the_same_discretion:
  fixes christ vicar :: "'e"
    and mayRemitAll :: "'e \<Rightarrow> bool"
    and imitates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "mayRemitAll christ"
      "imitates vicar christ"
      "(\<forall> x y. imitates x y \<longrightarrow> mayRemitAll y \<longrightarrow> mayRemitAll x)"
  shows "mayRemitAll vicar"
  using assms by blast

lemma measuring_a_penance_under_a_rule_from_the_fathers_excludes_unrestricted_choice_when_a_measure_is_unsuitable:
  fixes unsuitable :: "'e"
    and accordsWithOffense validMeasure :: "'e \<Rightarrow> bool"
  assumes "\<not> accordsWithOffense unsuitable"
      "(\<forall> x. validMeasure x \<longrightarrow> accordsWithOffense x)"
  shows "\<not> ((\<forall> x. validMeasure x))"
  using assms by blast

lemma the_possibility_of_an_indiscreet_measure_refutes_complete_arbitrariness:
  fixes choice :: "'e"
    and indiscreet permissible :: "'e \<Rightarrow> bool"
  assumes "indiscreet choice"
      "(\<forall> x. indiscreet x \<longrightarrow> \<not> permissible x)"
  shows "\<not> ((\<forall> x. permissible x))"
  using assms by blast

lemma discretion_governed_by_divine_direction_excludes_a_deliberately_unguided_measure:
  fixes act :: "'e"
    and guided lawfulExercise :: "'e \<Rightarrow> bool"
  assumes "\<not> guided act"
      "(\<forall> x. lawfulExercise x \<longrightarrow> guided x)"
  shows "\<not> lawfulExercise act"
  using assms by blast

lemma praise_for_prudence_identifies_a_condition_other_than_the_amount_remitted:
  fixes prudentSmall indiscreetLarge :: "'e"
    and amount :: "'e \<Rightarrow> nat"
    and praiseworthy :: "'e \<Rightarrow> bool"
  assumes "amount prudentSmall < amount indiscreetLarge"
      "praiseworthy prudentSmall"
      "\<not> praiseworthy indiscreetLarge"
  shows "\<not> ((\<forall> x y. amount x < amount y \<longrightarrow> praiseworthy x \<longrightarrow> praiseworthy y))"
  using assms by blast

lemma action_from_excellence_and_action_from_ministry_need_not_have_the_same_scope:
  fixes christ priest :: "'e"
    and canRemitAtOwnDiscretion holdsExcellence :: "'e \<Rightarrow> bool"
  assumes "canRemitAtOwnDiscretion christ"
      "(\<forall> x. canRemitAtOwnDiscretion x \<longrightarrow> holdsExcellence x)"
      "\<not> holdsExcellence priest"
  shows "canRemitAtOwnDiscretion christ \<and> \<not> canRemitAtOwnDiscretion priest"
  using assms by blast

end
