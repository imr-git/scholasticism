theory Aquinas_AngelicAndHumanUnderstandingAndTheGradesOfIntellectualNature
  imports Aquinas_TheCorruptionOfACompositeAndTheContinuedLifeOfItsForm
begin

lemma a_common_final_beatitude_yields_one_species_only_under_a_uniqueness_condition_on_the_kind_of_end_in_question:
  fixes soul angel :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and endOf :: "'kind \<Rightarrow> 'kind"
    and beatitude :: "'kind"
  assumes "endOf (species soul) = beatitude \<and> endOf (species angel) = beatitude"
    "\<forall> x y. endOf x = endOf y \<longrightarrow> x = y"
  shows "endOf (species soul) = endOf (species angel) \<and> species soul = species angel"
  using assms by metis

lemma the_shared_intellective_character_would_determine_one_species_if_it_supplied_the_last_specific_difference:
  fixes soul angel :: "'person"
    and intellectual :: "'person \<Rightarrow> bool"
    and lastDifference species :: "'person \<Rightarrow> 'kind"
  assumes "intellectual soul \<and> intellectual angel"
    "\<forall> x y. intellectual x \<longrightarrow> intellectual y \<longrightarrow> lastDifference x = lastDifference y"
    "\<forall> x y. lastDifference x = lastDifference y \<longrightarrow> species x = species y"
  shows "lastDifference soul = lastDifference angel \<and> species soul = species angel"
  using sharing_intellectuality_implies_sharing_a_species_only_if_it_is_the_ultimate_specific_difference[where left=soul and right=angel and intellectual=intellectual and lastDifference=lastDifference and species=species, OF assms] .

lemma counting_bodily_union_as_the_only_difference_excludes_specific_diversity_only_if_the_difference_itself_is_wholly_extrinsic:
  fixes bodilyUnion :: "'kind"
    and marksDifference extrinsic speciesBearing :: "'kind \<Rightarrow> bool"
    and differentSpecies :: "bool"
  assumes "\<forall> d. marksDifference d \<longrightarrow> d = bodilyUnion"
    "extrinsic bodilyUnion"
    "\<forall> d. extrinsic d \<longrightarrow> \<not> speciesBearing d"
    "differentSpecies \<longrightarrow> (\<exists> d. marksDifference d \<and> speciesBearing d)"
  shows "\<not> speciesBearing bodilyUnion \<and> \<not> differentSpecies"
  using assms by metis

lemma discursive_understanding_and_simple_intuition_can_share_a_source_in_wisdom_while_distinguishing_the_natural_modes_of_angel_and_soul:
  fixes angel soul :: "'person"
    and species mode :: "'person \<Rightarrow> 'kind"
    and direct discursive :: "'kind"
    and canIntuit :: "'person \<Rightarrow> bool"
  assumes "mode angel = direct"
    "mode soul = discursive \<and> canIntuit soul"
    "direct \<noteq> discursive"
    "\<forall> x y. species x = species y \<longrightarrow> mode x = mode y"
  shows "(species angel \<noteq> species soul \<and> mode angel \<noteq> mode soul) \<and> canIntuit soul"
  using assms by metis

lemma a_difference_in_the_history_of_willing_explains_different_assigned_conditions_under_origens_assumption_of_an_equal_beginning:
  fixes first second :: "'person"
    and initial choice later :: "'person \<Rightarrow> 'kind"
    and outcome :: "'kind \<Rightarrow> 'kind"
  assumes "initial first = initial second"
    "outcome (choice first) \<noteq> outcome (choice second)"
    "\<forall> p. later p = outcome (choice p)"
  shows "(initial first = initial second \<and> later first \<noteq> later second) \<and> choice first \<noteq> choice second"
  using equal_initial_conditions_and_divergent_free_choices_can_produce_unequal_later_conditions_in_origens_account[where first=first and second=second and initial=initial and choice=choice and later=later and outcome=outcome, OF assms] .

lemma the_unreceived_whiteness_cannot_be_multiplied_as_whiteness_in_two_distinct_subjects_is_multiplied:
  fixes white :: "'kind"
    and individual subsists receivable designatedMatter doubledBySubjects :: "'kind \<Rightarrow> bool"
  assumes "subsists white"
    "\<forall> f. subsists f \<longrightarrow> \<not> receivable f"
    "\<forall> f. subsists f \<longrightarrow> \<not> receivable f \<longrightarrow> individual f"
    "\<forall> f. designatedMatter f \<longrightarrow> receivable f"
    "\<forall> f. doubledBySubjects f \<longrightarrow> designatedMatter f"
  shows "(individual white \<and> \<not> designatedMatter white) \<and> \<not> doubledBySubjects white"
  using the_whitenesses_of_two_subjects_cannot_be_multiplied_by_the_same_rule_after_their_recipients_are_removed[where white=white and individual=individual and subsists=subsists and receivable=receivable and designatedMatter=designatedMatter and doubledBySubjects=doubledBySubjects, OF assms] .

lemma under_the_hypothesis_of_spiritual_matter_neither_formal_difference_nor_division_by_quantity_yields_two_incorporeal_members_of_one_species:
  fixes soul angel :: "'person"
    and species aptitude :: "'person \<Rightarrow> 'kind"
    and quantitative :: "bool"
  assumes "aptitude soul \<noteq> aptitude angel \<or> quantitative"
    "\<not> quantitative"
    "\<forall> x y. aptitude x \<noteq> aptitude y \<longrightarrow> species x \<noteq> species y"
  shows "(aptitude soul \<noteq> aptitude angel \<and> species soul \<noteq> species angel) \<and> \<not> quantitative"
  using assms by blast

lemma the_order_of_specific_perfections_if_granted_makes_the_difference_in_natural_grade_precede_comparison_of_moral_histories:
  fixes soul angel :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and grade :: "'person \<Rightarrow> nat"
  assumes "species soul \<noteq> species angel"
    "\<forall> x y. species x \<noteq> species y \<longrightarrow> grade x < grade y \<or> grade y < grade x"
  shows "grade soul \<noteq> grade angel \<and> \<not> (\<exists> n. \<forall> x. grade x = n)"
  using representing_distinct_species_by_distinct_ordered_grades_makes_one_uniform_grade_insufficient[where first=soul and second=angel and species=species and grade=grade, OF assms] .

lemma one_supernatural_end_shared_by_two_natures_does_not_identify_their_proximate_natural_ends:
  fixes soul angel :: "'person"
    and ultimate proximate species :: "'person \<Rightarrow> 'kind"
  assumes "ultimate soul = ultimate angel"
    "proximate soul \<noteq> proximate angel"
    "\<forall> x y. species x = species y \<longrightarrow> proximate x = proximate y"
  shows "(ultimate soul = ultimate angel \<and> species soul \<noteq> species angel) \<and> \<not> (\<forall> x y. ultimate x = ultimate y \<longrightarrow> species x = species y)"
  using assms by blast

lemma a_common_sensitive_or_intellectual_character_does_not_determine_every_members_specific_mode_of_life:
  fixes left right :: "'person"
    and intellectual :: "'person \<Rightarrow> bool"
    and mode species :: "'person \<Rightarrow> 'kind"
  assumes "intellectual left \<and> intellectual right"
    "mode left \<noteq> mode right"
    "\<forall> x y. species x = species y \<longrightarrow> mode x = mode y"
  shows "(intellectual left \<and> intellectual right \<and> species left \<noteq> species right) \<and> \<not> (\<forall> x y. intellectual x \<longrightarrow> intellectual y \<longrightarrow> species x = species y)"
  using assms by blast

lemma the_body_can_be_external_to_the_souls_essence_while_an_intrinsic_aptitude_for_bodily_union_distinguishes_its_natural_mode:
  fixes soul angel :: "'kind"
    and subsists fitted part complete :: "'kind \<Rightarrow> bool"
  assumes "subsists soul"
    "fitted soul"
    "\<forall> x. fitted x \<longrightarrow> part x"
    "\<forall> x. part x \<longrightarrow> \<not> complete x"
    "\<not> fitted angel"
  shows "(subsists soul \<and> part soul \<and> \<not> complete soul) \<and> soul \<noteq> angel"
  proof -
  note h = a_part_with_its_own_subsistence_still_falls_short_of_completeness_in_the_human_species[where soul=soul and subsists=subsists and fitted=fitted and part=part and complete=complete, OF assms(1-4)]
  show ?thesis using h assms by blast
qed

end
