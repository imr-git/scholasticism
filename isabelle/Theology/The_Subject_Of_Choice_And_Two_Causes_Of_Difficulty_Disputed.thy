theory The_Subject_Of_Choice_And_Two_Causes_Of_Difficulty_Disputed
  imports Two_Senses_Of_Continence_And_The_Wording_Of_Ambroses_Objection_Disputed
begin

lemma proportion_to_the_matter_of_a_virtue_does_not_make_the_bearer_of_a_passion_the_bearer_of_the_virtue_that_resists_it: "\<not> (\<forall>(a :: deliberate_choice_case) (b :: deliberate_choice_case). sees_reason_to_resist a = sees_reason_to_resist b \<longrightarrow> has_contrary_appetite a = has_contrary_appetite b \<longrightarrow> chooses_resistance a = chooses_resistance b)"
  using reason_and_appetite_can_agree_between_cases_while_choice_differs by blast

lemma andronicuss_attribution_to_the_appetite_names_a_mover_without_identifying_the_immediate_subject_of_choice:
  fixes moves exercises :: "'f \<Rightarrow> 'a \<Rightarrow> bool"
    and appetite will :: "'f"
    and choice :: "'a"
  assumes "moves appetite choice"
    "exercises will choice"
    "appetite \<noteq> will"
  shows "\<exists> f g. moves f choice \<and> exercises g choice \<and> f \<noteq> g"
  using assms by blast

lemma the_inference_by_elimination_needs_to_exclude_regulation_of_a_passion_located_in_another_power:
  fixes bears regulates :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and will :: "'f"
    and passion :: "'p"
  assumes "regulates will passion"
    "\<not> bears will passion"
  shows "\<not> (\<forall> f p. regulates f p \<longrightarrow> bears f p)"
  using assms by blast

lemma a_continent_persons_remaining_contrary_desire_is_evidence_against_locating_the_virtue_in_an_already_ordered_appetite:
  fixes retainsContraryDesire appetiteOrderedInThisRespect :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "retainsContraryDesire person"
    "\<forall> p. appetiteOrderedInThisRespect p \<longrightarrow> \<not> retainsContraryDesire p"
  shows "\<not> appetiteOrderedInThisRespect person"
  using assms by blast

lemma resisting_a_passion_and_ordering_it_at_its_source_are_two_relations_to_the_same_matter:
  fixes choosesRight ordered fullyTemperate :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "choosesRight caseAtIssue"
    "\<not> ordered caseAtIssue"
    "\<forall> a. fullyTemperate a \<longrightarrow> ordered a"
  shows "\<exists> a. choosesRight a \<and> \<not> fullyTemperate a"
  by (rule temperance_adds_an_ordering_of_appetite_to_the_good_choice[where choosesRight=choosesRight and orderedAppetite=ordered and fullyTemperate=fullyTemperate and resistance=caseAtIssue, OF assms])

lemma the_will_can_remain_the_subject_of_choice_as_the_moving_consideration_varies_between_reason_and_appetite:
  fixes subject mover :: "'a \<Rightarrow> 'f"
    and resistance yielding :: "'a"
    and will reason appetite :: "'f"
  assumes "subject resistance = will \<and> subject yielding = will"
    "mover resistance = reason \<and> mover yielding = appetite"
    "reason \<noteq> appetite"
  shows "subject resistance = subject yielding \<and> mover resistance \<noteq> mover yielding"
  using assms by metis

lemma the_ability_of_the_will_to_resist_a_passion_does_not_require_the_passion_to_inhere_in_the_will:
  fixes bears resists :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and appetite will :: "'f"
    and passion :: "'p"
  assumes "bears appetite passion"
    "resists will passion"
    "\<not> bears will passion"
  shows "bears appetite passion \<and> resists will passion \<and> \<not> (\<forall> f p. resists f p \<longrightarrow> bears f p)"
  using assms by blast

lemma sirachs_language_of_incomparable_worth_requires_a_comparison_class_before_it_can_rank_all_virtues:
  fixes firstInClass firstAbsolutely :: "'v \<Rightarrow> bool"
    and continence :: "'v"
  assumes "firstInClass continence"
    "\<not> firstAbsolutely continence"
  shows "\<not> (\<forall> v. firstInClass v \<longrightarrow> firstAbsolutely v)"
  by (rule preeminence_in_a_genus_does_not_entail_preeminence_among_all_virtues[where firstInClass=firstInClass and firstAbsolutely=firstAbsolutely and virginity=continence, OF assms])

lemma pauls_necessary_condition_for_the_crown_is_not_yet_a_monotone_rule_ranking_every_struggle:
  fixes lawfulCompetitor crowned :: "'a \<Rightarrow> bool"
    and greaterDifficulty greaterReward :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "\<forall> a. crowned a \<longrightarrow> lawfulCompetitor a"
    "crowned first"
    "greaterDifficulty first second"
    "\<not> greaterReward first second"
  shows "lawfulCompetitor first \<and> \<not> (\<forall> a b. greaterDifficulty a b \<longrightarrow> greaterReward a b)"
  using assms by blast

lemma the_rank_of_the_immediate_faculty_does_not_alone_measure_the_extent_of_rational_order_in_the_whole_person:
  fixes hasHigherImmediateFaculty betterIntegration :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and first second :: "'h"
  assumes "hasHigherImmediateFaculty first second"
    "\<not> betterIntegration first second"
  shows "\<not> (\<forall> a b. hasHigherImmediateFaculty a b \<longrightarrow> betterIntegration a b)"
  using assms by blast

lemma cicero_and_andronicuss_allied_classification_places_continence_in_a_different_relation_from_a_proper_species: "temperate_relation Continence_Of_Will = Temperate_Ally \<and> temperate_relation Chastity_Of_Act = Temperate_Species"
  by simp

lemma the_two_readings_of_sirach_restrict_the_superlative_to_a_genus_or_to_material_wealth:
  fixes inEitherDomain isVirtue :: "'a \<Rightarrow> bool"
    and otherVirtue :: "'a"
  assumes "isVirtue otherVirtue"
    "\<not> inEitherDomain otherVirtue"
  shows "\<not> (\<forall> a. isVirtue a \<longrightarrow> inEitherDomain a)"
  using assms by blast

lemma the_significance_of_difficulty_can_reverse_when_its_cause_changes_from_external_pressure_to_formation_by_charity: "\<exists>rank :: bool \<Rightarrow> bool \<Rightarrow> nat. rank False True > rank False False \<and> rank True False > rank True True"
  by (rule exI[where x="\<lambda>(formed :: bool) (harder :: bool). if formed = harder then (0::nat) else 1"]) simp

lemma the_rational_good_reaches_further_when_the_sensory_appetite_as_well_as_the_will_accords_with_it:
  fixes goodChoice sensoryOrder temperance :: "'a \<Rightarrow> bool"
    and resistance :: "'a"
  assumes "goodChoice resistance"
    "\<not> sensoryOrder resistance"
    "\<forall> a. temperance a \<longrightarrow> sensoryOrder a"
  shows "\<exists> a. goodChoice a \<and> \<not> temperance a"
  by (rule temperance_adds_an_ordering_of_appetite_to_the_good_choice[where choosesRight=goodChoice and orderedAppetite=sensoryOrder and fullyTemperate=temperance and resistance=resistance, OF assms])

end
