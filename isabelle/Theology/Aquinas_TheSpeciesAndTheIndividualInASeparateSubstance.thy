theory Aquinas_TheSpeciesAndTheIndividualInASeparateSubstance
  imports Aquinas_WhatCanCountAsEvidenceForTheNumberOfAngels Lombard_Bodies_And_Orders_Arguments
begin

lemma sharing_intellectuality_implies_sharing_a_species_only_if_it_is_the_ultimate_specific_difference:
  fixes left right :: "'person"
    and intellectual :: "'person \<Rightarrow> bool"
    and lastDifference species :: "'person \<Rightarrow> 'kind"
  assumes "intellectual left \<and> intellectual right"
    "\<forall> x y. intellectual x \<longrightarrow> intellectual y \<longrightarrow> lastDifference x = lastDifference y"
    "\<forall> x y. lastDifference x = lastDifference y \<longrightarrow> species x = species y"
  shows "lastDifference left = lastDifference right \<and> species left = species right"
  using assms by blast

lemma variation_in_acuity_preserves_one_species_if_it_is_a_variation_in_the_intensity_of_one_and_the_same_form:
  fixes left right :: "'person"
    and form species :: "'person \<Rightarrow> 'kind"
    and acuity :: "'person \<Rightarrow> nat"
  assumes "form left = form right"
    "acuity left < acuity right"
    "\<forall> x y. form x = form y \<longrightarrow> species x = species y"
  shows "species left = species right \<and> left \<noteq> right"
  using assms by (metis less_irrefl)

lemma a_common_species_on_one_side_of_a_division_does_not_make_the_species_on_its_other_side_uniform:
  fixes soul first second :: "'person"
    and isSoul angel :: "'person \<Rightarrow> bool"
    and species :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> x. isSoul x \<longrightarrow> species x = species soul"
    "angel first \<and> angel second"
    "\<forall> x. angel x \<longrightarrow> \<not> isSoul x"
    "species first \<noteq> species second"
  shows "(\<not> isSoul first \<and> \<not> isSoul second) \<and> ((\<forall> x. isSoul x \<longrightarrow> species x = species soul) \<and> \<not> (\<forall> x y. angel x \<longrightarrow> angel y \<longrightarrow> species x = species y))"
  using assms by blast

lemma a_requirement_of_many_angels_does_not_decide_whether_the_multiplicity_lies_within_one_species:
  fixes left right :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
  assumes "left \<noteq> right"
    "\<forall> x y. species x = species y \<longrightarrow> x = y"
  shows "(left \<noteq> right \<and> species left \<noteq> species right) \<and> \<not> (\<exists> x y. species x = species y \<and> x \<noteq> y)"
  using assms by blast

lemma an_order_can_contain_unequal_ranks_without_settling_whether_the_ranks_are_differences_of_species:
  fixes first second :: "'person"
    and order species :: "'person \<Rightarrow> 'kind"
    and dignity :: "'person \<Rightarrow> nat"
  assumes "order first = order second"
    "dignity first < dignity second"
    "\<forall> x y. species x = species y \<longrightarrow> dignity x = dignity y"
  shows "(order first = order second \<and> species first \<noteq> species second) \<and> \<not> (\<forall> x y. order x = order y \<longrightarrow> dignity x = dignity y)"
  using one_heavenly_order_can_include_members_with_unequal_dignity[where first=first and second=second and order=order and dignity=dignity] assms by (metis less_irrefl)

lemma the_material_individuation_premise_rules_out_two_distinct_angels_of_one_species_even_within_one_order:
  fixes left right :: "'person"
    and species order :: "'person \<Rightarrow> 'kind"
    and angel materiallyIndividuated :: "'person \<Rightarrow> bool"
  assumes "\<forall> x y. x \<noteq> y \<longrightarrow> species x = species y \<longrightarrow> materiallyIndividuated x"
    "\<forall> x. angel x \<longrightarrow> \<not> materiallyIndividuated x"
    "angel left \<and> angel right"
    "order left = order right"
    "left \<noteq> right"
  shows "(order left = order right \<and> species left \<noteq> species right) \<and> \<not> (\<forall> x y. angel x \<longrightarrow> angel y \<longrightarrow> order x = order y \<longrightarrow> species x = species y)"
  using distinct_angels_differ_in_species[where speciesOf=species and angel=angel and materiallyIndividuated=materiallyIndividuated] assms by blast

lemma the_whitenesses_of_two_subjects_cannot_be_multiplied_by_the_same_rule_after_their_recipients_are_removed:
  fixes white :: "'kind"
    and individual subsists receivable designatedMatter doubledBySubjects :: "'kind \<Rightarrow> bool"
  assumes "subsists white"
    "\<forall> f. subsists f \<longrightarrow> \<not> receivable f"
    "\<forall> f. subsists f \<longrightarrow> \<not> receivable f \<longrightarrow> individual f"
    "\<forall> f. designatedMatter f \<longrightarrow> receivable f"
    "\<forall> f. doubledBySubjects f \<longrightarrow> designatedMatter f"
  shows "(individual white \<and> \<not> designatedMatter white) \<and> \<not> doubledBySubjects white"
  using individuation_by_subsistence_need_not_involve_a_material_receiver[where f=white and individual=individual and subsists=subsists and receivable=receivable and designated_matter=designatedMatter] assms by blast

lemma the_alternative_of_spiritual_matter_would_distinguish_receptive_powers_and_even_genera_on_the_stated_account:
  fixes left right :: "'person"
    and power genus species :: "'person \<Rightarrow> 'kind"
    and quantitativeDifference :: "bool"
  assumes "power left \<noteq> power right"
    "\<not> quantitativeDifference"
    "\<forall> x y. power x \<noteq> power y \<longrightarrow> genus x \<noteq> genus y"
    "\<forall> x y. species x = species y \<longrightarrow> genus x = genus y"
  shows "(\<not> quantitativeDifference \<and> genus left \<noteq> genus right) \<and> species left \<noteq> species right"
  using assms by blast

lemma a_common_sensitive_nature_can_be_specified_in_more_than_one_way_without_adding_a_higher_kind_of_soul:
  fixes first second :: "'person"
    and sensitive higherSoul :: "'person \<Rightarrow> bool"
    and determination species :: "'person \<Rightarrow> 'kind"
  assumes "sensitive first \<and> sensitive second"
    "\<not> higherSoul first \<and> \<not> higherSoul second"
    "determination first \<noteq> determination second"
    "\<forall> a b. species a = species b \<longrightarrow> determination a = determination b"
  shows "((sensitive first \<and> sensitive second) \<and> (\<not> higherSoul first \<and> \<not> higherSoul second)) \<and> species first \<noteq> species second"
  using assms by blast

lemma intensity_of_one_form_and_rank_of_different_forms_have_different_consequences_for_species:
  fixes mild intense fire air :: "'kind"
    and species :: "'kind \<Rightarrow> 'kind"
    and strength grade :: "'kind \<Rightarrow> nat"
  assumes "species mild = species intense \<and> strength mild < strength intense"
    "grade air < grade fire"
    "\<forall> x y. species x = species y \<longrightarrow> grade x = grade y"
  shows "(species mild = species intense \<and> mild \<noteq> intense) \<and> species fire \<noteq> species air"
  using assms by (metis less_irrefl)

lemma adding_a_species_can_increase_specific_variety_where_adding_another_individual_of_an_existing_species_does_not:
  fixes newKind oldKind :: "'kind"
    and persons kinds :: "'kind \<Rightarrow> nat"
    and better :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "persons newKind = persons oldKind"
    "kinds oldKind < kinds newKind"
    "\<forall> x y. persons x = persons y \<longrightarrow> kinds y < kinds x \<longrightarrow> better x y"
  shows "better newKind oldKind \<and> newKind \<noteq> oldKind"
  using assms by (metis less_irrefl)

lemma unbounded_repetition_of_individuals_has_no_last_stage_that_would_supply_the_agents_determinate_goal:
  shows "(\<forall>n::nat. n < n+1) \<and> \<not> (\<exists>last::nat. \<forall>n::nat. n \<le> last)"
  using the_existence_of_ordered_degrees_does_not_supply_a_worst_degree_even_with_a_minimum by simp

end
