theory Acting_Under_A_New_Condition_And_The_Loss_Of_The_Sign
  imports Substantial_Bearers_And_Dimensive_Quantity
begin

lemma a_separated_quality_could_not_affect_matter_if_the_required_likeness_consisted_in_having_matter_now:
  fixes agent :: "'f"
    and nowInMatter producesMaterialForm :: "'f \<Rightarrow> bool"
  assumes "\<not> nowInMatter agent"
    "\<forall> x. producesMaterialForm x \<longrightarrow> nowInMatter x"
  shows "\<not> producesMaterialForm agent"
  using assms by blast

lemma preservation_of_the_previous_manner_of_being_allows_likeness_to_a_material_form_without_current_inherence:
  fixes species natural :: "'f"
    and mode :: "'f \<Rightarrow> 'm"
    and inMatter :: "'f \<Rightarrow> bool"
  assumes "mode species = mode natural"
    "inMatter natural"
    "\<not> inMatter species"
  shows "(\<exists> f. inMatter f \<and> mode species = mode f) \<and> \<not> inMatter species"
  using assms by blast

lemma a_hammers_dependence_on_a_smith_would_rule_out_the_qualities_activity_if_its_only_principal_were_the_departed_substantial_form:
  fixes quality :: "'f"
    and naturalPrincipalActive instrumentActs :: "'f \<Rightarrow> bool"
  assumes "\<not> naturalPrincipalActive quality"
    "\<forall> f. instrumentActs f \<longrightarrow> naturalPrincipalActive f"
  shows "\<not> instrumentActs quality"
  using assms by blast

lemma instrumental_activity_can_remain_under_a_first_agent_after_removal_of_the_usual_created_principal:
  fixes after :: "'t"
    and firstAgent naturalForm works :: "'t \<Rightarrow> bool"
  assumes "firstAgent after"
    "\<not> naturalForm after"
    "\<forall> t. firstAgent t \<longrightarrow> works t"
  shows "(works after \<and> \<not> naturalForm after) \<and> \<not> (\<forall> t. works t \<longrightarrow> naturalForm t)"
  by (rule the_first_cause_can_sustain_the_effect_after_a_secondary_prerequisite_is_removed_on_the_premises_of_the_book_of_causes[where stage=after and primarySupport=firstAgent and secondaryPresent=naturalForm and effect=works, OF assms(1-3)])

lemma an_accidents_inability_to_give_substantial_form_by_its_own_power_rules_out_all_such_action_only_if_instrumental_action_is_excluded:
  fixes quality :: "'e"
    and hasSubstantialPower producesSubstantialEffect :: "'e \<Rightarrow> bool"
  assumes "\<not> hasSubstantialPower quality"
    "\<forall> x. producesSubstantialEffect x \<longrightarrow> hasSubstantialPower x"
  shows "\<not> producesSubstantialEffect quality"
  using assms by blast

lemma an_instrument_disposing_matter_for_substantial_change_can_share_in_a_principals_power_that_exceeds_its_own:
  fixes quality principal :: "'e"
    and actsThrough :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and ableInOwnRight contributes :: "'e \<Rightarrow> bool"
  assumes "actsThrough quality principal"
    "ableInOwnRight principal"
    "\<forall> x y. actsThrough x y \<longrightarrow> ableInOwnRight y \<longrightarrow> contributes x"
    "\<not> ableInOwnRight quality"
  shows "contributes quality \<and> \<not> (\<forall> e. contributes e \<longrightarrow> ableInOwnRight e)"
  using assms by blast

lemma sensation_itself_supplies_an_external_patient_of_the_remaining_qualities:
  fixes species senseOrgan :: "'e"
    and sensedBy affects :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sensedBy species senseOrgan"
    "species \<noteq> senseOrgan"
    "\<forall> x y. sensedBy x y \<longrightarrow> affects x y"
  shows "\<exists> y. species \<noteq> y \<and> affects species y"
  using assms by blast

lemma preservation_of_a_qualities_actual_mode_of_being_preserves_its_prior_range_of_actions_on_aquinas_principle:
  fixes before after :: "'t"
    and mode :: "'t \<Rightarrow> 'm"
    and power :: "'m \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "mode before = mode after"
  shows "\<forall> action. power (mode before) action \<longleftrightarrow> power (mode after) action"
  using assms by simp

lemma requiring_every_corruption_to_separate_form_from_present_matter_would_exclude_corruption_of_the_species:
  fixes species :: "'e"
    and hasMatter corruptible :: "'e \<Rightarrow> bool"
  assumes "\<not> hasMatter species"
    "\<forall> x. corruptible x \<longrightarrow> hasMatter x"
  shows "\<not> corruptible species"
  using assms by blast

lemma a_corruption_that_removes_a_material_mode_of_being_can_be_described_even_when_the_form_has_lost_its_material_bearer:
  fixes species :: "'e"
    and materialMode canLoseMode corruptible inheres :: "'e \<Rightarrow> bool"
  assumes "materialMode species"
    "\<forall> x. materialMode x \<longrightarrow> canLoseMode x"
    "\<forall> x. canLoseMode x \<longrightarrow> corruptible x"
    "\<not> inheres species"
  shows "corruptible species \<and> \<not> inheres species"
  using assms by blast

lemma the_argument_from_spiritual_substances_requires_every_form_without_a_subject_to_have_their_intrinsic_incorruptibility:
  fixes quality :: "'e"
    and presentlySeparate naturallySubsisting corruptible :: "'e \<Rightarrow> bool"
  assumes "presentlySeparate quality"
    "\<forall> x. presentlySeparate x \<longrightarrow> naturallySubsisting x"
    "\<forall> x. naturallySubsisting x \<longrightarrow> \<not> corruptible x"
  shows "\<not> corruptible quality"
  using assms by blast

lemma an_accident_can_be_currently_subjectless_and_still_lack_the_natural_independence_invoked_for_spiritual_substances:
  fixes quality :: "'e"
    and apt inheres subsistsNaturally substance :: "'e \<Rightarrow> bool"
  assumes "apt quality"
    "\<not> inheres quality"
    "\<forall> x. apt x \<longrightarrow> \<not> subsistsNaturally x"
    "\<forall> x. substance x \<longrightarrow> subsistsNaturally x"
  shows "(apt quality \<and> \<not> inheres quality) \<and> \<not> substance quality"
  by (rule preserving_an_accidents_aptitude_for_inherence_need_not_preserve_actual_inherence_or_make_it_a_substance[where quality=quality and aptToInhere=apt and actuallyInheres=inheres and selfSubsistingByNature=subsistsNaturally and isSubstance=substance, OF assms(1-4)])

lemma excluding_natural_and_miraculous_corruption_separately_would_exclude_all_corruption_on_the_proposed_exhaustive_division:
  fixes species :: "'c"
    and natural miraculous corrupts :: "'c \<Rightarrow> bool"
  assumes "\<forall> x. corrupts x \<longrightarrow> natural x \<or> miraculous x"
    "\<not> natural species"
    "\<not> miraculous species"
  shows "\<not> corrupts species"
  using assms by blast

lemma a_miraculous_origin_of_a_power_and_its_natural_subsequent_exercise_can_have_different_causes:
  fixes gift operation :: "'e"
    and miraculous natural :: "'e \<Rightarrow> bool"
    and depends :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "miraculous gift"
    "natural operation \<and> \<not> miraculous operation"
    "depends operation gift"
  shows "(\<exists> e. depends operation e \<and> miraculous e) \<and> natural operation \<and> \<not> (\<forall> x y. depends x y \<longrightarrow> miraculous y \<longrightarrow> miraculous x)"
  using assms by blast

lemma an_observed_instance_of_spoilage_refutes_an_unqualified_claim_that_no_consecrated_species_can_spoil:
  fixes host :: "'e"
    and consecrated spoils corruptible :: "'e \<Rightarrow> bool"
  assumes "consecrated host"
    "spoils host"
    "\<forall> x. spoils x \<longrightarrow> corruptible x"
  shows "\<not> (\<forall> x. consecrated x \<longrightarrow> \<not> corruptible x)"
  using assms by blast

lemma slight_and_kind_destroying_changes_yield_different_verdicts_under_the_prior_substances_counterfactual_threshold:
  fixes slight destructive :: "'c"
    and altered wouldPreserveBread presenceRemains :: "'c \<Rightarrow> bool"
  assumes "altered slight \<and> altered destructive"
    "wouldPreserveBread slight \<and> \<not> wouldPreserveBread destructive"
    "\<forall> c. presenceRemains c \<longleftrightarrow> wouldPreserveBread c"
  shows "(presenceRemains slight \<and> \<not> presenceRemains destructive) \<and> \<not> (\<forall> c. altered c \<longrightarrow> \<not> presenceRemains c)"
  using assms by blast

end
