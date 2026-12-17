theory Aquinas_SupplementNaturalEndsAndPrintedReplies
  imports Aquinas_SupplementTimeAndCircumstances
begin

lemma the_appeal_to_custom_requires_treating_the_disputed_norm_as_having_the_same_status_as_a_first_precept:
  fixes arrangement :: "'e"
    and onceBlameless contraryToFirstPrecept :: "'e \<Rightarrow> bool"
  assumes "onceBlameless arrangement"
      "(\<forall> x. contraryToFirstPrecept x \<longrightarrow> \<not> onceBlameless x)"
  shows "\<not> contraryToFirstPrecept arrangement"
  using assms by blast

lemma the_absence_of_a_written_prohibition_excludes_a_natural_precept_only_if_every_such_precept_has_already_been_enacted:
  fixes norm :: "'e"
    and expresslySanctioned naturallyDirected :: "'e \<Rightarrow> bool"
  assumes "\<not> expresslySanctioned norm"
      "(\<forall> x. naturallyDirected x \<longrightarrow> expresslySanctioned x)"
  shows "\<not> naturallyDirected norm"
  using assms by blast

lemma an_arrangement_that_allows_generation_refutes_a_claim_of_impossibility_of_generation_but_says_nothing_by_itself_about_other_ends:
  fixes arrangement :: "'e"
    and generationPossible principallyFrustratedByLossOfGeneration :: "'e \<Rightarrow> bool"
  assumes "generationPossible arrangement"
      "(\<forall> x. principallyFrustratedByLossOfGeneration x \<longrightarrow> \<not> generationPossible x)"
  shows "\<not> principallyFrustratedByLossOfGeneration arrangement"
  using assms by blast

lemma a_single_species_with_a_different_practice_refutes_a_proposed_uniform_pattern_across_all_animals:
  fixes species :: "'e"
    and animalSpecies oneToOne :: "'e \<Rightarrow> bool"
  assumes "animalSpecies species \<and> \<not> oneToOne species"
  shows "\<not> ((\<forall> x. animalSpecies x \<longrightarrow> oneToOne x))"
  using assms by blast

lemma the_artisan_analogy_demonstrates_the_possibility_of_one_agent_with_several_objects_without_deciding_marital_cooperation:
  fixes artisan first second :: "'e"
    and worksOn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "first \<noteq> second"
      "worksOn artisan first \<and> worksOn artisan second"
  shows "(\<exists> actor x y. x \<noteq> y \<and> worksOn actor x \<and> worksOn actor y)"
  using assms by blast

lemma what_is_present_at_creation_need_not_be_indispensable_to_the_principal_end_alone:
  fixes good :: "'e"
    and presentAtCreation requiredForPrincipalEnd facilitatesSecondaryEnd :: "'e \<Rightarrow> bool"
  assumes "presentAtCreation good"
      "facilitatesSecondaryEnd good"
      "\<not> requiredForPrincipalEnd good"
  shows "(presentAtCreation good \<and> facilitatesSecondaryEnd good) \<and> \<not> requiredForPrincipalEnd good"
  using assms by blast

lemma simultaneous_unconditional_promises_conflict_when_the_two_performances_cannot_coincide:
  fixes occasion :: "'e"
    and firstDue secondDue allDemandsMet :: "'e \<Rightarrow> bool"
  assumes "firstDue occasion \<and> secondDue occasion"
      "(\<forall> x. firstDue x \<longrightarrow> secondDue x \<longrightarrow> \<not> allDemandsMet x)"
  shows "\<not> allDemandsMet occasion"
  using assms by blast

lemma the_golden_rule_objection_uses_equivalence_of_the_two_role_reversals_in_addition_to_aversion_to_one_of_them:
  fixes first reverseSituation :: "'e"
    and rejects ethicallyExcluded :: "'e \<Rightarrow> bool"
    and equivalentReversal :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "rejects reverseSituation"
      "equivalentReversal reverseSituation first"
      "(\<forall> x y. rejects x \<longrightarrow> equivalentReversal x y \<longrightarrow> ethicallyExcluded y)"
  shows "ethicallyExcluded first"
  using assms by blast

lemma the_argument_from_jealousy_assumes_that_the_natural_aversion_alleged_in_the_case_establishes_a_natural_law_prohibition:
  fixes sharing :: "'e"
    and contraryToNaturalAversion contraryToLaw :: "'e \<Rightarrow> bool"
  assumes "contraryToNaturalAversion sharing"
      "(\<forall> x. contraryToNaturalAversion x \<longrightarrow> contraryToLaw x)"
  shows "contraryToLaw sharing"
  using assms by blast

datatype end_obstruction = NoEndObstruction | EndHindered | EndPrevented
datatype natural_precept_assessment = NoPreceptObstruction | DerivedPrecept | PrimaryPrecept
fun classification_by_ends :: "end_obstruction \<Rightarrow> end_obstruction \<Rightarrow> natural_precept_assessment" where
 "classification_by_ends EndPrevented s = PrimaryPrecept" |
 "classification_by_ends NoEndObstruction NoEndObstruction = NoPreceptObstruction" |
 "classification_by_ends p s = DerivedPrecept"
lemma complete_obstruction_of_the_primary_end_and_partial_or_secondary_obstructions_yield_different_levels_of_natural_precept:
 "(classification_by_ends p s = PrimaryPrecept \<longleftrightarrow> p = EndPrevented) \<and>
  (classification_by_ends p s = NoPreceptObstruction \<longleftrightarrow> p = NoEndObstruction \<and> s = NoEndObstruction) \<and>
  classification_by_ends NoEndObstruction EndHindered = DerivedPrecept"
 by (cases p; cases s) auto

lemma first_precepts_and_conclusions_differ_in_the_influence_granted_to_custom:
  fixes first derived :: "'e"
    and variesWithCustom :: "'e \<Rightarrow> bool"
  assumes "\<not> variesWithCustom first"
      "variesWithCustom derived"
  shows "first \<noteq> derived"
  using assms by auto

lemma derivation_from_natural_principles_does_not_suffice_for_the_special_coercive_force_assigned_to_positive_enactment:
  fixes rule :: "'e"
    and naturallyDerived enacted coerciveInSpecifiedSense :: "'e \<Rightarrow> bool"
  assumes "naturallyDerived rule"
      "\<not> enacted rule"
      "(\<forall> x. coerciveInSpecifiedSense x \<longrightarrow> enacted x)"
  shows "naturallyDerived rule \<and> \<not> coerciveInSpecifiedSense rule"
  using assms by blast

lemma the_three_senses_of_natural_right_do_not_give_the_same_classification_to_plural_marriage_in_the_authors_account:
  fixes practice :: "'e"
    and againstSpeciesDirectedReason againstDivinelyGivenLaw againstCommonAnimalRule :: "'e \<Rightarrow> bool"
  assumes "againstSpeciesDirectedReason practice"
      "againstDivinelyGivenLaw practice"
      "\<not> againstCommonAnimalRule practice"
  shows "(againstSpeciesDirectedReason practice \<and> againstDivinelyGivenLaw practice) \<and> \<not> againstCommonAnimalRule practice"
  using assms by blast

lemma being_given_in_an_unimpaired_original_state_can_mark_a_secondary_perfection_without_showing_it_necessary_for_the_primary_end:
  fixes originalFeature :: "'e"
    and givenInOriginalState helpsSecondaryEnd neededForMainEnd :: "'e \<Rightarrow> bool"
  assumes "givenInOriginalState originalFeature \<and> helpsSecondaryEnd originalFeature"
      "\<not> neededForMainEnd originalFeature"
  shows "\<not> ((\<forall> x. givenInOriginalState x \<longrightarrow> neededForMainEnd x)) \<and> helpsSecondaryEnd originalFeature"
  using assms by blast

lemma the_time_needed_for_generation_is_distinct_from_a_universal_temporal_claim_under_the_remedial_end:
  fixes occasion :: "'e"
    and generationRequires remedialAccountRequires :: "'e \<Rightarrow> bool"
  assumes "\<not> generationRequires occasion"
      "remedialAccountRequires occasion"
  shows "\<not> ((\<forall> t. remedialAccountRequires t \<longrightarrow> generationRequires t))"
  using assms by blast

lemma the_printed_proportionality_reply_needs_an_additional_difference_in_upbringing_to_assign_unequal_primary_end_obstructions:
  fixes first reversedCase :: "'e"
    and preservesGeneration preservesUpbringing certaintyOfPaternity :: "'e \<Rightarrow> bool"
  assumes "preservesGeneration first"
      "preservesUpbringing first"
      "preservesGeneration reversedCase"
      "\<not> certaintyOfPaternity reversedCase"
      "(\<forall> x. preservesUpbringing x \<longrightarrow> certaintyOfPaternity x)"
  shows "(preservesGeneration first \<and> preservesUpbringing first) \<and> (preservesGeneration reversedCase \<and> \<not> preservesUpbringing reversedCase)"
  using assms by blast

lemma the_attributed_difference_in_jealousy_depends_on_a_claim_relating_cognitive_judgment_to_appetitive_aversion:
  fixes first reversedCase :: "'e"
    and assessedContrariety feltAversion :: "'e \<Rightarrow> nat"
  assumes "assessedContrariety first < assessedContrariety reversedCase"
      "(\<forall> x y. assessedContrariety x < assessedContrariety y \<longrightarrow> feltAversion x < feltAversion y)"
  shows "feltAversion first < feltAversion reversedCase"
  using assms by blast

end
