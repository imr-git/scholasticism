theory Aquinas_SupplementPassionAndDominion
  imports Aquinas_SupplementIndividualDifferencesAndActs
begin

lemma placing_mortality_in_an_invariant_definition_of_human_nature_would_entail_passibility:
  fixes saint :: "'person"
    and human mortal passible :: "'person \<Rightarrow> bool"
  assumes "human saint"
    "\<forall> x. human x \<longrightarrow> mortal x"
    "\<forall> x. mortal x \<longrightarrow> passible x"
  shows "mortal saint \<and> passible saint"
  using assms by auto

lemma shared_matter_yields_vulnerability_only_if_its_remaining_potential_can_be_actualized:
  fixes body element :: "'kind"
    and commonMatter canTakeForm affectedBy :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "commonMatter body element"
    "\<forall> a b. commonMatter a b \<longrightarrow> canTakeForm a b"
    "\<forall> a b. canTakeForm a b \<longrightarrow> affectedBy a b"
  shows "canTakeForm body element \<and> affectedBy body element"
  using assms by auto

lemma opposed_constituents_entail_damaging_action_only_if_their_interaction_can_escape_regulation:
  fixes hot cold :: "'kind"
    and contrary opposedAction :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and harmful :: "bool"
  assumes "contrary hot cold"
    "\<forall> a b. contrary a b \<longrightarrow> opposedAction a b"
    "opposedAction hot cold \<longrightarrow> harmful"
  shows "harmful"
  using assms by auto

lemma retaining_a_determinate_humor_entails_possible_illness_only_with_the_objections_conflict_assumption:
  fixes conflict :: "bodily_moisture_role \<Rightarrow> bool"
    and illness :: "bool"
  assumes "retained_moisture DeterminateHumor \<longrightarrow> conflict DeterminateHumor"
    "conflict DeterminateHumor \<longrightarrow> illness"
  shows "illness"
  using assms the_medieval_classification_retains_determinate_constituents_and_incorporated_moisture_while_excluding_waste_export_and_transit[where r=DeterminateHumor] by blast

lemma the_argument_from_scars_to_passibility_requires_counting_the_visible_mark_as_a_present_defect:
  fixes scar vulnerability :: "nat"
    and permitted :: "nat \<Rightarrow> bool"
  assumes "vulnerability \<le> scar"
    "permitted scar"
    "\<forall> a b. a \<le> b \<longrightarrow> permitted b \<longrightarrow> permitted a"
  shows "permitted vulnerability"
  using assms by auto

lemma pauls_incorruption_excludes_the_passibility_that_carries_a_capacity_for_corruption:
  fixes saint :: "'person"
    and canCorrupt canSuffer :: "'person \<Rightarrow> bool"
  assumes "\<not> canCorrupt saint"
    "\<forall> x. canSuffer x \<longrightarrow> canCorrupt x"
  shows "\<not> canSuffer saint"
  using assms by auto

lemma a_body_that_no_agent_can_overpower_escapes_every_harm_that_requires_overpowering:
  fixes saint :: "'person"
    and strength :: "'person \<Rightarrow> nat"
    and injures :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. strength x \<le> strength saint"
    "\<forall> x y. injures x y \<longrightarrow> strength y < strength x"
  shows "\<not> (\<exists> x. injures x saint)"
  proof
  assume "\<exists>x. injures x saint"
  then obtain x where "injures x saint" by blast
  then have "strength saint < strength x" using assms(2)[rule_format, of x saint] by blast
  with assms(1)[rule_format, of x] show False by arith
qed

lemma retaining_an_elements_constitutive_cause_excludes_complete_removal_of_its_proper_quality_under_the_first_accounts_own_principles:
  fixes element :: "'kind"
    and causeRemains properQuality :: "'kind \<Rightarrow> bool"
  assumes "causeRemains element"
    "\<forall> e. causeRemains e \<longrightarrow> properQuality e"
  shows "properQuality element \<and> \<not> (causeRemains element \<and> \<not> properQuality element)"
  using assms by blast

lemma the_variety_of_mixed_tissues_in_the_authors_elemental_theory_excludes_suspending_every_elemental_action:
  fixes flesh bone :: "'kind"
    and mixture :: "'kind \<Rightarrow> nat"
    and acts :: "'kind \<Rightarrow> bool"
  assumes "mixture flesh \<noteq> mixture bone"
    "\<forall> x y. mixture x \<noteq> mixture y \<longrightarrow> (acts x \<or> acts y)"
  shows "\<not> (\<forall> x. \<not> acts x)"
  using assms(2)[rule_format, of flesh bone] assms(1) by blast

lemma the_same_external_prevention_can_occur_without_the_intrinsic_gift_it_is_supposed_to_explain:
  fixes current :: "'kind"
    and externallyPreserved hasGift :: "'kind \<Rightarrow> bool"
  assumes "externallyPreserved current \<and> \<not> hasGift current"
  shows "\<not> (\<forall> k. externallyPreserved k \<longrightarrow> hasGift k)"
  using assms by auto

lemma the_fifth_body_explanation_requires_a_constituent_excluded_by_the_authors_account_of_human_composition:
  fixes celestialConstituent governsElements naturalExplanation :: "bool"
  assumes "\<not> celestialConstituent"
    "naturalExplanation \<longrightarrow> governsElements"
    "governsElements \<longrightarrow> celestialConstituent"
  shows "\<not> naturalExplanation"
  using assms by auto

lemma a_solely_celestial_natural_cause_conflicts_with_the_attribution_of_glorious_transformation_to_christ:
  fixes propertyOfGlory christTransforms purelyNatural :: "bool"
  assumes "christTransforms"
    "christTransforms \<longrightarrow> propertyOfGlory"
    "purelyNatural \<longrightarrow> \<not> propertyOfGlory"
  shows "propertyOfGlory \<and> \<not> purelyNatural"
  using assms by auto

lemma adding_celestial_predominance_does_not_remove_elemental_potency_while_its_essential_principles_remain:
  fixes dominates elementalPrinciples materialPotency :: "bool"
  assumes "dominates \<longrightarrow> elementalPrinciples"
    "elementalPrinciples \<longrightarrow> materialPotency"
  shows "\<not> (dominates \<and> \<not> materialPotency)"
  using assms by auto

lemma unbroken_dominion_excludes_every_harmful_alteration_that_would_displace_the_bodys_proper_form:
  fixes receiving :: "'kind"
    and harms displaces weakens receptive :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. \<not> weakens k"
    "\<forall> k. harms k \<longrightarrow> displaces k"
    "\<forall> k. displaces k \<longrightarrow> weakens k"
    "receptive receiving"
  shows "(\<forall> k. \<not> harms k) \<and> receptive receiving"
  using assms by blast

lemma retaining_constitutive_contraries_across_states_does_not_make_mortality_an_essential_predicate:
  fixes current restored :: "'kind"
    and composite mortal :: "'kind \<Rightarrow> bool"
  assumes "composite current \<and> composite restored"
    "mortal current"
    "\<not> mortal restored"
  shows "(\<exists> k. composite k \<and> mortal k) \<and> \<not> (\<forall> k. composite k \<longrightarrow> mortal k)"
  using assms by auto

lemma a_bound_potency_can_persist_without_any_admissible_finite_stage_realizing_the_contrary:
  fixes state :: "nat \<Rightarrow> nat"
    and properDisposition contrary :: "nat"
  assumes "state 0 = properDisposition"
    "\<forall> n. state n = properDisposition \<longrightarrow> state (n + 1) = properDisposition"
    "properDisposition \<noteq> contrary"
  shows "\<forall> n. state n \<noteq> contrary"
  proof -
    have stable: "state n = properDisposition" for n
    proof (induction n)
      case 0 then show ?case using assms(1) by simp
    next
      case (Suc n) then show ?case using assms(2)[rule_format, of n] by simp
    qed
    with assms(3) show ?thesis by auto
  qed

lemma an_instrument_conformed_to_its_principal_agent_cannot_injure_what_that_agent_preserves:
  fixes elemental conforms destructive :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. elemental k \<longrightarrow> conforms k"
    "\<forall> k. conforms k \<longrightarrow> \<not> destructive k"
  shows "\<not> (\<exists> k. elemental k \<and> destructive k)"
  using assms by auto

lemma a_furnaces_distinct_effects_on_wood_and_on_the_youths_exclude_a_uniform_action_rule:
  fixes wood youth :: "'kind"
    and exposed burns :: "'kind \<Rightarrow> bool"
  assumes "exposed wood \<and> exposed youth"
    "burns wood \<and> \<not> burns youth"
  shows "(\<exists> k. exposed k \<and> burns k) \<and> \<not> (\<forall> k. exposed k \<longrightarrow> burns k)"
  using assms by auto

lemma a_visible_sign_of_martyrdom_is_compatible_with_the_restoration_of_an_amputated_member:
  fixes scar limb :: "'kind"
    and visible missing restored :: "'kind \<Rightarrow> bool"
  assumes "visible scar \<and> \<not> missing scar"
    "restored limb"
    "\<forall> k. restored k \<longrightarrow> \<not> missing k"
  shows "(\<exists> k. visible k \<and> \<not> missing k) \<and> \<not> missing limb"
  using assms by auto

end
