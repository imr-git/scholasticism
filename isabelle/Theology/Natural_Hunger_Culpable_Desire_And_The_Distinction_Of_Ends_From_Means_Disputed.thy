theory Natural_Hunger_Culpable_Desire_And_The_Distinction_Of_Ends_From_Means_Disputed
  imports Approximation_Dispensation_And_The_Difference_Between_Custom_And_A_Physical_Premise_Disputed
begin

lemma matthew_fifteens_denial_about_the_food_substance_excludes_gluttony_only_if_the_object_and_its_disordered_desire_are_identified:
  fixes materialFood defiles sinful :: "'a \<Rightarrow> bool"
    and object :: "'a"
  assumes "materialFood object"
    "\<forall> a. materialFood a \<longrightarrow> \<not> defiles a"
    "\<forall> a. sinful a \<longrightarrow> defiles a"
  shows "\<not> sinful object"
  using assms by blast

lemma difficulty_in_discerning_need_excludes_culpability_only_insofar_as_the_relevant_failure_is_unavoidable:
  fixes difficultToJudge unavoidable culpable :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "difficultToJudge caseAtIssue"
    "\<forall> a. difficultToJudge a \<longrightarrow> unavoidable a"
    "\<forall> a. unavoidable a \<longrightarrow> \<not> culpable a"
  shows "\<not> culpable caseAtIssue"
  using assms by blast

lemma the_first_natural_movement_of_hunger_does_not_itself_satisfy_the_definition_of_a_disordered_appetite:
  fixes wantsFood withinMeasure gluttonous :: "'a \<Rightarrow> bool"
    and hunger :: "'a"
  assumes "wantsFood hunger"
    "withinMeasure hunger"
    "\<forall> a. gluttonous a \<longrightarrow> \<not> withinMeasure a"
  shows "\<exists> a. wantsFood a \<and> \<not> gluttonous a"
  by (rule desire_for_food_can_be_present_without_the_disorder_named_gluttony[where appetite=hunger and wantsFood=wantsFood and withinMeasure=withinMeasure and gluttonous=gluttonous]) (use assms in auto)+

lemma gregorys_image_of_an_internal_enemy_applies_to_the_disordered_appetite_that_opposes_rational_measure:
  fixes disordered contraryToVirtue culpable :: "'a \<Rightarrow> bool"
    and appetite :: "'a"
  assumes "disordered appetite"
    "\<forall> a. disordered a \<longrightarrow> contraryToVirtue a"
    "\<forall> a. contraryToVirtue a \<longrightarrow> culpable a"
  shows "culpable appetite"
  using assms by blast

lemma a_foods_substance_and_the_choice_directed_toward_it_can_have_different_spiritual_evaluations:
  fixes defilesByNature :: "'f \<Rightarrow> bool"
    and morallyDisordered :: "'a \<Rightarrow> bool"
    and directedAt :: "'a \<Rightarrow> 'f \<Rightarrow> bool"
    and choice :: "'a"
    and food :: "'f"
  assumes "\<not> defilesByNature food"
    "morallyDisordered choice"
    "directedAt choice food"
  shows "\<exists> a f. directedAt a f \<and> morallyDisordered a \<and> \<not> defilesByNature f"
  using assms by blast

lemma mistaking_an_amount_for_whats_needed_does_not_by_itself_establish_a_knowing_choice_of_excess_for_pleasure:
  fixes exceeds believedNecessary knowinglyExcess gluttonousInThisSense :: "'a \<Rightarrow> bool"
    and mistaken :: "'a"
  assumes "exceeds mistaken"
    "believedNecessary mistaken"
    "\<forall> a. believedNecessary a \<longrightarrow> \<not> knowinglyExcess a"
    "\<forall> a. gluttonousInThisSense a \<longrightarrow> knowinglyExcess a"
  shows "exceeds mistaken \<and> \<not> gluttonousInThisSense mistaken"
  using assms by blast

lemma a_vegetative_need_over_which_the_agent_has_no_rational_governance_differs_from_the_disorder_considered_in_sensitive_appetite:
  fixes vegetative rationallyGovernable imputableDisorder :: "'a \<Rightarrow> bool"
    and hunger :: "'a"
  assumes "vegetative hunger"
    "\<forall> a. vegetative a \<longrightarrow> \<not> rationallyGovernable a"
    "\<forall> a. imputableDisorder a \<longrightarrow> rationallyGovernable a"
  shows "\<not> imputableDisorder hunger"
  using assms by blast

lemma an_omitted_direct_prohibition_in_the_decalogue_excludes_a_grave_fault_only_if_every_grave_fault_has_that_form:
  fixes directlyOpposesTen grave :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "\<not> directlyOpposesTen choice"
    "\<forall> a. grave a \<longrightarrow> directlyOpposesTen a"
  shows "\<not> grave choice"
  using assms by blast

lemma the_lack_of_an_immediate_injury_to_a_neighbor_or_a_direct_act_against_god_requires_a_further_premise_to_exclude_every_offense_against_charity:
  fixes directlyInjures preferenceAgainstCharity grave :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "\<not> directlyInjures choice"
    "\<not> preferenceAgainstCharity choice"
    "\<forall> a. grave a \<longrightarrow> directlyInjures a \<or> preferenceAgainstCharity a"
  shows "\<not> grave choice"
  using assms by blast

lemma augustines_qualification_of_a_smaller_excess_leaves_open_the_case_of_abandoning_the_ultimate_end:
  fixes exceeds rejectsEnd :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "exceeds act"
    "\<not> rejectsEnd act"
  shows "\<not> (\<forall> a. exceeds a \<longrightarrow> rejectsEnd a)"
  by (rule a_defect_in_the_use_of_means_differs_from_abandoning_the_due_end[where desire=act and exceedsMeasure=exceeds and abandonsDueEnd=rejectsEnd]) (use assms in auto)+

lemma gregorys_argument_from_the_loss_of_virtues_requires_a_genuine_loss_attributable_to_the_dominant_fault:
  fixes producesLoss grave :: "'a \<Rightarrow> bool"
    and dominant :: "'a"
  assumes "producesLoss dominant"
    "\<forall> a. producesLoss a \<longrightarrow> grave a"
  shows "grave dominant"
  using assms by blast

lemma the_sabbath_precept_can_be_related_to_a_disordered_ultimate_end_through_the_rest_it_signifies:
  fixes signifiesRest setApart permitsWorship :: "'d \<Rightarrow> bool"
    and sabbath :: "'d"
  assumes "signifiesRest sabbath"
    "setApart sabbath"
    "\<forall> d. setApart d \<longrightarrow> permitsWorship d"
  shows "signifiesRest sabbath \<and> permitsWorship sabbath"
  by (rule the_sabbath_signifies_divine_rest_through_a_time_set_apart[where seventh=sabbath and recallsRest=signifiesRest and setApart=setApart and permitsLeisureForWorship=permitsWorship]) (use assms in auto)+

lemma preferring_a_particular_pleasure_to_the_love_due_to_god_can_make_the_fault_grave_by_its_end:
  fixes prefersPleasureToGod opposedToCharity graveByEnd :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "prefersPleasureToGod choice"
    "\<forall> a. prefersPleasureToGod a \<longrightarrow> opposedToCharity a"
    "\<forall> a. opposedToCharity a \<longrightarrow> graveByEnd a"
  shows "graveByEnd choice"
  by (rule the_end_sought_in_glory_can_place_it_in_conflict_with_charity[where desire=choice and prefersGloryToGod=prefersPleasureToGod and opposedToCharity=opposedToCharity and graveByEnd=graveByEnd]) (use assms in auto)+

lemma the_augustinian_judgment_on_faults_of_means_can_be_restricted_to_cases_that_retain_the_due_end:
  fixes excessive retainsEnd venial :: "'a \<Rightarrow> bool"
    and smaller graveCase :: "'a"
  assumes "\<forall> a. excessive a \<longrightarrow> retainsEnd a \<longrightarrow> venial a"
    "excessive smaller \<and> retainsEnd smaller"
    "\<not> retainsEnd graveCase"
  shows "venial smaller \<and> \<not> retainsEnd graveCase"
  using assms by blast

lemma the_loss_of_virtue_may_be_attributed_to_a_further_fault_occasioned_by_the_original_one:
  fixes occasions :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and destroysVirtue :: "'a \<Rightarrow> bool"
    and first further :: "'a"
  assumes "occasions first further"
    "destroysVirtue further"
  shows "\<exists> a. occasions first a \<and> destroysVirtue a"
  using assms by blast

end
