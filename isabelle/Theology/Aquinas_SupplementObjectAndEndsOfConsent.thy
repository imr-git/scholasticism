theory Aquinas_SupplementObjectAndEndsOfConsent
  imports Aquinas_SupplementFreedomConditionsAndAuthority
begin

lemma opposition_to_a_vow_proves_explicit_intention_of_an_act_only_if_granting_the_capacity_cannot_itself_conflict_with_the_vow:
  fixes desiredMarriage :: "'e"
    and conflictsWithVow explicitlyIntendsAct grantsContraryPower :: "'e \<Rightarrow> bool"
  assumes "conflictsWithVow desiredMarriage"
      "(\<forall> x. conflictsWithVow x \<longrightarrow> explicitlyIntendsAct x \<or> grantsContraryPower x)"
      "\<not> grantsContraryPower desiredMarriage"
  shows "explicitlyIntendsAct desiredMarriage"
  using assms by blast

lemma concluding_that_intercourse_is_the_only_distinguishing_object_requires_excluding_a_distinct_marital_capacity:
  fixes physicalAct :: "'e"
    and forbiddenBetweenSiblings objectOfMaritalConsent :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. objectOfMaritalConsent x \<longrightarrow> forbiddenBetweenSiblings x)"
      "(\<forall> x. forbiddenBetweenSiblings x \<longrightarrow> x = physicalAct)"
  shows "(\<forall> x. objectOfMaritalConsent x \<longrightarrow> x = physicalAct)"
  using assms by blast

lemma the_failure_of_a_condition_excluding_intercourse_would_imply_an_explicit_act_intention_only_if_the_condition_left_the_marital_capacity_intact:
  fixes condition :: "'e"
    and excludesPower excludesExplicitAct incompatible :: "'e \<Rightarrow> bool"
  assumes "incompatible condition"
      "(\<forall> x. incompatible x \<longrightarrow> excludesPower x \<or> excludesExplicitAct x)"
      "\<not> excludesPower condition"
  shows "excludesExplicitAct condition"
  using assms by blast

lemma correspondence_between_initiation_and_consummation_fixes_the_explicit_object_only_under_a_rule_identifying_power_and_operation:
  fixes initiation consummation :: "'e"
    and physicalAct :: "'f"
    and explicitObject :: "'e \<Rightarrow> 'f"
    and corresponds :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "corresponds initiation consummation"
      "explicitObject consummation = physicalAct"
      "(\<forall> x y. corresponds x y \<longrightarrow> explicitObject x = explicitObject y)"
  shows "explicitObject initiation = physicalAct"
  using assms by metis

lemma the_tradition_about_john_supplies_a_marital_consent_without_explicit_assent_to_intercourse_on_the_authors_premises:
  fixes john :: "'e"
    and consentedToMarriage virginInMind explicitlyConsentedToAct :: "'e \<Rightarrow> bool"
  assumes "consentedToMarriage john \<and> virginInMind john"
      "(\<forall> x. explicitlyConsentedToAct x \<longrightarrow> \<not> virginInMind x)"
  shows "(\<exists> x. consentedToMarriage x \<and> \<not> explicitlyConsentedToAct x)"
  using assms by blast

lemma the_essential_object_of_consent_excludes_a_nonessential_operation_under_the_argument_from_effect_to_cause:
  fixes physicalAct :: "'e"
    and essentialToMarriage essentialExplicitObject :: "'e \<Rightarrow> bool"
  assumes "\<not> essentialToMarriage physicalAct"
      "(\<forall> x. essentialExplicitObject x \<longrightarrow> essentialToMarriage x)"
  shows "\<not> essentialExplicitObject physicalAct"
  using assms by blast

lemma granting_power_over_a_deposit_can_violate_an_obligation_even_before_the_goods_are_handed_over:
  fixes deposit :: "'e"
    and entrusted grantsUnauthorizedPower actuallyDelivered violatesDuty :: "'e \<Rightarrow> bool"
  assumes "entrusted deposit \<and> grantsUnauthorizedPower deposit \<and> \<not> actuallyDelivered deposit"
      "(\<forall> x. entrusted x \<longrightarrow> grantsUnauthorizedPower x \<longrightarrow> violatesDuty x)"
  shows "violatesDuty deposit \<and> \<not> actuallyDelivered deposit"
  using assms by blast

lemma the_unavailability_of_a_marital_power_between_siblings_gives_a_second_distinguishing_feature_besides_its_act:
  fixes power act :: "'e"
    and forbiddenBetweenSiblings :: "'e \<Rightarrow> bool"
  assumes "power \<noteq> act"
      "forbiddenBetweenSiblings power \<and> forbiddenBetweenSiblings act"
  shows "\<not> ((\<forall> x. forbiddenBetweenSiblings x \<longrightarrow> x = act))"
  using assms by blast

lemma a_condition_negating_the_power_conflicts_with_marriage_even_when_it_mentions_the_act:
  fixes condition :: "'e"
    and removesPower compatible :: "'e \<Rightarrow> bool"
  assumes "removesPower condition"
      "(\<forall> x. compatible x \<longrightarrow> \<not> removesPower x)"
  shows "\<not> compatible condition"
  using assms by blast

lemma the_power_operation_relation_accounts_for_consummation_without_making_operation_an_explicit_object_at_initiation:
  fixes union :: "'e"
    and powerAtInitiation operationAtConsummation explicitAtInitiation :: "'e \<Rightarrow> bool"
  assumes "powerAtInitiation union"
      "operationAtConsummation union"
      "\<not> explicitAtInitiation union"
  shows "((\<exists> x. powerAtInitiation x \<and> operationAtConsummation x)) \<and> \<not> ((\<forall> x. operationAtConsummation x \<longrightarrow> explicitAtInitiation x))"
  using assms by blast

lemma one_principal_end_excludes_other_motives_only_if_the_institutions_end_is_each_partys_only_possible_intention:
  fixes procreation :: "'e"
    and institutedEnd personalMotive :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. institutedEnd x \<longrightarrow> x = procreation)"
      "(\<forall> x. personalMotive x \<longrightarrow> institutedEnd x)"
  shows "(\<forall> x. personalMotive x \<longrightarrow> x = procreation)"
  using assms by blast

lemma an_improperly_motivated_act_excludes_a_divinely_grounded_bond_only_if_the_act_and_the_bond_have_the_same_attribution:
  fixes agreement :: "'e"
    and disorderedMotive agentActFromGod bondFromGod marriage :: "'e \<Rightarrow> bool"
  assumes "disorderedMotive agreement"
      "(\<forall> x. disorderedMotive x \<longrightarrow> \<not> agentActFromGod x)"
      "(\<forall> x. bondFromGod x \<longrightarrow> agentActFromGod x)"
      "(\<forall> x. marriage x \<longrightarrow> bondFromGod x)"
  shows "\<not> marriage agreement"
  using assms by blast

lemma the_absence_of_the_intended_benefit_excludes_a_sacrament_only_if_it_excludes_the_intention_to_confer_the_sacrament:
  fixes agreement :: "'e"
    and intendsBenefit intendsSacrament valid :: "'e \<Rightarrow> bool"
  assumes "\<not> intendsBenefit agreement"
      "(\<forall> x. intendsSacrament x \<longrightarrow> intendsBenefit x)"
      "(\<forall> x. valid x \<longrightarrow> intendsSacrament x)"
  shows "\<not> valid agreement"
  using assms by blast

lemma the_goodness_of_a_bond_and_a_bad_personal_motive_are_compatible_with_the_one_way_boethian_maxim:
  fixes goodEnd goodAct :: "'e \<Rightarrow> bool"
    and bond :: "'e"
  assumes "(\<forall> x. goodEnd x \<longrightarrow> goodAct x)"
      "goodAct bond"
      "\<not> goodEnd bond"
  shows "((\<forall> x. goodEnd x \<longrightarrow> goodAct x)) \<and> \<not> ((\<forall> x. goodAct x \<longrightarrow> goodEnd x))"
  using assms by blast

lemma the_purity_of_the_signified_union_excludes_a_defect_in_the_agents_motive_only_if_their_operation_is_the_sign:
  fixes ceremony :: "'e"
    and agentsAimDefective signDefective realMarriage :: "'e \<Rightarrow> bool"
  assumes "agentsAimDefective ceremony"
      "(\<forall> x. agentsAimDefective x \<longrightarrow> signDefective x)"
      "(\<forall> x. realMarriage x \<longrightarrow> \<not> signDefective x)"
  shows "\<not> realMarriage ceremony"
  using assms by blast

lemma a_gain_seeking_minister_can_supply_an_analogy_of_validity_with_personal_fault:
  fixes baptism marriage :: "'e"
    and orientedToGain valid :: "'e \<Rightarrow> bool"
  assumes "orientedToGain baptism \<and> valid baptism"
      "(\<forall> x y. orientedToGain x \<longrightarrow> valid x \<longrightarrow> orientedToGain y \<longrightarrow> valid y)"
      "orientedToGain marriage"
  shows "valid marriage"
  using assms by blast

lemma the_masters_examples_supply_distinct_motives_for_which_a_presently_consented_union_can_stand:
  fixes peace gain :: "'e"
    and honestMotive lessHonestMotive marriageWithMotive :: "'e \<Rightarrow> bool"
  assumes "honestMotive peace \<and> marriageWithMotive peace"
      "lessHonestMotive gain \<and> marriageWithMotive gain"
  shows "((\<exists> x. honestMotive x \<and> marriageWithMotive x)) \<and> ((\<exists> x. lessHonestMotive x \<and> marriageWithMotive x))"
  using assms by blast

lemma one_principal_end_and_several_secondary_or_incidental_ends_can_be_jointly_realized:
  fixes principal secondary incidental :: "'e"
    and firstEnd additionalEnd :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. firstEnd x \<longleftrightarrow> x = principal)"
      "additionalEnd secondary \<and> additionalEnd incidental"
      "secondary \<noteq> incidental"
  shows "((\<exists> x. firstEnd x)) \<and> ((\<exists> x y. additionalEnd x \<and> additionalEnd y \<and> x \<noteq> y))"
  using assms by blast

lemma a_good_effect_can_depend_on_a_causal_feature_distinct_from_the_defect_in_the_act:
  fixes act :: "'e"
    and child :: "'f"
    and wrongAsWilled naturalCausalPower :: "'e \<Rightarrow> bool"
    and generates :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and goodEffect :: "'f \<Rightarrow> bool"
  assumes "wrongAsWilled act"
      "naturalCausalPower act \<and> generates act child"
      "goodEffect child"
  shows "(\<exists> x y. wrongAsWilled x \<and> naturalCausalPower x \<and> generates x y \<and> goodEffect y)"
  using assms by blast

lemma genuine_sacramental_intention_can_coexist_with_failure_to_seek_the_intended_fruit:
  fixes agreement :: "'e"
    and intendsSacrament intendsBenefit valid :: "'e \<Rightarrow> bool"
  assumes "intendsSacrament agreement \<and> \<not> intendsBenefit agreement"
      "(\<forall> x. intendsSacrament x \<longrightarrow> valid x)"
  shows "valid agreement \<and> \<not> intendsBenefit agreement"
  using assms by blast

lemma a_bad_end_attributable_to_the_agents_need_not_be_an_end_intrinsic_to_marriage:
  fixes motive :: "'e"
    and agentEnd institutionalEnd good :: "'e \<Rightarrow> bool"
  assumes "agentEnd motive"
      "\<not> good motive"
      "(\<forall> x. institutionalEnd x \<longrightarrow> good x)"
  shows "agentEnd motive \<and> \<not> institutionalEnd motive"
  using assms by blast

lemma the_spousal_union_itself_can_signify_christ_and_the_church_without_the_agents_defective_operation_being_the_sign:
  fixes union act :: "'e"
    and signifiesSpousalMystery defectiveMotive :: "'e \<Rightarrow> bool"
  assumes "signifiesSpousalMystery union"
      "defectiveMotive act \<and> \<not> signifiesSpousalMystery act"
  shows "((\<exists> x. signifiesSpousalMystery x)) \<and> ((\<exists> x. defectiveMotive x \<and> \<not> signifiesSpousalMystery x))"
  using assms by blast

end
