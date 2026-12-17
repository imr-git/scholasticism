theory Aquinas_SupplementKindsOfIncorruptibility
  imports Aquinas_SupplementBrightnessOfTheElements Aquinas_HumanSoul
begin

lemma the_continued_need_for_ornament_preserves_organisms_only_if_their_present_ornamental_role_persists:
  fixes plant beast :: "'kind"
    and ornament survives :: "'kind \<Rightarrow> bool"
  assumes "ornament plant \<and> ornament beast"
    "\<forall> k. ornament k \<longrightarrow> survives k"
  shows "survives plant \<and> survives beast"
  using assms by auto

lemma the_comparison_of_service_includes_animals_plants_and_minerals_if_service_alone_suffices:
  fixes beast plant mineral :: "'kind"
    and serves glorified :: "'kind \<Rightarrow> bool"
  assumes "serves beast \<and> serves plant \<and> serves mineral"
    "\<forall> k. serves k \<longrightarrow> glorified k"
  shows "glorified beast \<and> glorified plant \<and> glorified mineral"
  using assms by auto

lemma a_perfect_universe_would_retain_every_present_species_if_its_requirements_were_invariant_across_states:
  fixes plant :: "'kind"
    and nowRequired laterRequired presentLater :: "'kind \<Rightarrow> bool"
  assumes "nowRequired plant"
    "\<forall> k. nowRequired k \<longrightarrow> laterRequired k"
    "\<forall> k. laterRequired k \<longrightarrow> presentLater k"
  shows "presentLater plant"
  using assms by auto

lemma preservation_of_elements_reaches_higher_living_forms_only_if_survival_is_monotone_in_that_rank:
  fixes element plant :: "'kind"
    and formRank :: "'kind \<Rightarrow> nat"
    and survives :: "'kind \<Rightarrow> bool"
  assumes "survives element"
    "formRank element < formRank plant"
    "\<forall> x y. formRank x < formRank y \<longrightarrow> survives x \<longrightarrow> survives y"
  shows "survives plant"
  using assms(1,2) assms(3)[rule_format, where x=element and y=plant] by blast

lemma an_unlimited_species_end_follows_only_with_an_unlimited_scope_for_natural_appetite:
  fixes aims speciesExists :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. aims n"
    "\<forall> n. aims n \<longrightarrow> speciesExists n"
  shows "\<forall> n. speciesExists n"
  using assms by auto

lemma an_impossible_individual_and_a_uniform_judgment_of_retention_exclude_partial_survival:
  fixes gone :: "'kind"
    and retained sameForm :: "'kind \<Rightarrow> bool"
  assumes "\<not> sameForm gone"
    "retained gone \<longrightarrow> sameForm gone"
    "\<forall> x y. retained x \<longrightarrow> retained y"
  shows "\<forall> x. \<not> retained x"
  using assms(1,2) assms(3)[rule_format, where y=gone] by blast

lemma a_species_assumed_to_depend_on_continual_generation_cannot_endure_after_the_motion_sustaining_generation_ceases:
  fixes complete generation motion species :: "bool"
  assumes "complete"
    "complete \<longrightarrow> \<not> generation"
    "motion \<longrightarrow> generation"
    "species \<longrightarrow> motion"
  shows "\<not> species"
  using the_end_of_generation_yields_cessation_of_its_cosmological_instrument_under_a_purpose_limited_rule[where complete=complete and continuedGeneration=generation and continuedMotion=motion, OF assms(1,2,3)] assms(4) by blast

lemma ending_the_need_for_nutrition_excludes_a_resource_only_if_it_has_no_remaining_purpose:
  fixes plant beast :: "'kind"
    and remains hasOffice :: "'kind \<Rightarrow> bool"
    and nutrition :: "bool"
  assumes "\<not> nutrition"
    "\<forall> k. remains k \<longrightarrow> hasOffice k"
    "\<forall> k. hasOffice k \<longrightarrow> nutrition"
  shows "\<not> remains plant \<and> \<not> remains beast"
  using assms by auto

lemma a_kind_corruptible_in_whole_parts_and_form_fails_all_three_routes_to_incorruption:
  fixes mixed :: "'kind"
    and whole parts form renewed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. renewed k \<longrightarrow> whole k \<or> parts k \<or> form k"
    "\<not> whole mixed \<and> \<not> parts mixed \<and> \<not> form mixed"
  shows "\<not> renewed mixed"
  using assms by auto

lemma the_persistence_of_the_rational_form_supplies_the_human_case_even_where_the_bodily_whole_dissolves:
  fixes soul :: "'kind"
    and perSe perAccidens corruptible subsists pureForm losesForm :: "'kind \<Rightarrow> bool"
    and humanQualified :: "bool"
  assumes "\<forall> k. corruptible k \<longrightarrow> perSe k \<or> perAccidens k"
    "subsists soul"
    "\<forall> k. subsists k \<longrightarrow> \<not> perAccidens k"
    "pureForm soul"
    "\<forall> k. perSe k \<longrightarrow> losesForm k"
    "\<forall> k. pureForm k \<longrightarrow> \<not> losesForm k"
    "(\<not> corruptible soul) \<longrightarrow> humanQualified"
  shows "humanQualified"
  using two_modes_of_corruption_are_excluded_for_a_subsistent_form[where soul=soul and perSe=perSe and perAccidens=perAccidens and corruptible=corruptible and subsists=subsists and pureForm=pureForm and losesForm=losesForm, OF assms(1,2,3,4,5,6)] assms(7) by blast

lemma an_ornament_defined_by_exercising_elemental_powers_has_no_such_office_when_the_corresponding_activity_ends:
  fixes organism :: "'kind"
    and adorns exercises :: "'kind \<Rightarrow> bool"
    and activeOrder :: "bool"
  assumes "\<forall> k. adorns k \<longrightarrow> exercises k"
    "\<forall> k. exercises k \<longrightarrow> activeOrder"
    "\<not> activeOrder"
  shows "\<not> adorns organism"
  using assms by auto

lemma merit_on_anothers_behalf_cannot_supply_an_incapacity_in_the_recipient:
  fixes animal :: "'kind"
    and free ownMerit capable meritedFor :: "'kind \<Rightarrow> bool"
  assumes "\<not> free animal \<and> \<not> capable animal"
    "\<forall> k. ownMerit k \<longrightarrow> free k"
    "\<forall> k. meritedFor k \<longrightarrow> capable k"
  shows "\<not> ownMerit animal \<and> \<not> meritedFor animal"
  using assms by auto

lemma being_required_by_one_state_of_perfection_need_not_be_required_by_every_state:
  fixes plant :: "'kind"
    and presentRequired finalRequired fitted :: "'kind \<Rightarrow> bool"
  assumes "presentRequired plant"
    "\<not> fitted plant"
    "\<forall> k. finalRequired k \<longrightarrow> fitted k"
  shows "\<not> (\<forall> k. presentRequired k \<longrightarrow> finalRequired k)"
  using assms by auto

lemma ordering_by_incorruption_may_reverse_an_order_by_the_perfection_of_the_living_form:
  fixes plant element :: "'kind"
    and life persistence :: "'kind \<Rightarrow> nat"
  assumes "life element < life plant"
    "persistence plant < persistence element"
  shows "\<not> (\<forall> x y. life x < life y \<longrightarrow> persistence x < persistence y)"
  using assms by (metis less_asym)

lemma an_appetite_scoped_to_the_duration_of_its_cause_can_be_fulfilled_even_when_the_species_ceases_afterward:
  fixes endTime :: "nat"
    and acts aims species :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. aims n \<longrightarrow> acts n"
    "\<forall> n. acts n \<longrightarrow> species n"
    "\<not> species endTime"
  shows "(\<forall> n. aims n \<longrightarrow> species n) \<and> \<not> aims endTime"
  using assms by auto

end
