theory Aquinas_SupplementIntegrityAndParts
  imports Aquinas_SupplementPartsAndPosition
begin

lemma cessation_of_an_organs_activity_would_make_it_superfluous_if_activity_were_its_only_end:
  fixes organ :: "'e"
    and acts necessary :: "'e \<Rightarrow> bool"
  assumes "\<not> acts organ"
      "(\<forall> x. necessary x \<longrightarrow> acts x)"
  shows "\<not> necessary organ"
  using assms by blast

lemma the_objections_exhaustive_dilemma_would_exclude_a_bodily_cavity_if_both_vacuum_and_the_only_proposed_contents_were_excluded:
  fixes cavity empty waste :: "bool"
  assumes "cavity \<longrightarrow> empty \<or> waste"
      "\<not> empty"
      "\<not> waste"
  shows "\<not> cavity"
  using assms by blast

lemma an_absent_member_could_be_excluded_from_reward_only_if_personal_reward_depended_on_each_members_own_meritorious_work:
  fixes limb :: "'e"
    and personallyEarned restored :: "'e \<Rightarrow> bool"
  assumes "\<not> personallyEarned limb"
      "(\<forall> x. restored x \<longrightarrow> personallyEarned x)"
  shows "\<not> restored limb"
  using assms by blast

lemma a_ranking_by_bodily_integrity_extends_restoration_from_a_lesser_to_a_more_constitutive_member_under_the_stated_monotonicity_rule:
  fixes hair organ :: "nat"
    and restored :: "nat \<Rightarrow> bool"
  assumes "restored hair"
      "hair \<le> organ"
      "(\<forall> x y. restored x \<longrightarrow> x \<le> y \<longrightarrow> restored y)"
  shows "restored organ"
  using assms by blast

lemma perfect_restoration_requires_the_presence_of_each_member_counted_as_necessary_to_integrity:
  fixes organ :: "'e"
    and necessary present :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. necessary x \<longrightarrow> present x)"
      "necessary organ"
  shows "present organ"
  using assms by blast

lemma full_correspondence_between_the_form_and_the_body_requires_each_member_included_in_the_forms_plan:
  fixes member contained manifested :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. member x \<longrightarrow> contained x)"
      "(\<forall> x. contained x \<longrightarrow> manifested x)"
  shows "(\<forall> x. member x \<longrightarrow> manifested x)"
  using assms by blast

lemma manifesting_a_capacity_can_give_an_organ_a_role_when_its_familiar_activity_is_absent:
  fixes member :: "'e"
    and manifests operates :: "'e \<Rightarrow> bool"
  assumes "manifests member \<and> \<not> operates member"
  shows "\<not> ((\<forall> x. manifests x \<longrightarrow> operates x))"
  using assms by blast

lemma a_body_cavity_filled_with_a_different_fluid_is_neither_empty_nor_full_of_waste:
  fixes lumen :: "'e"
    and containsFluid empty containsWaste :: "'e \<Rightarrow> bool"
  assumes "containsFluid lumen \<and> \<not> containsWaste lumen"
      "(\<forall> x. containsFluid x \<longrightarrow> \<not> empty x)"
  shows "\<not> (empty lumen \<or> containsWaste lumen)"
  using assms by blast

lemma the_agent_of_the_whole_work_can_receive_an_integral_reward_even_when_a_member_did_not_take_part_in_that_work:
  fixes person limb :: "'e"
    and earns restored :: "'e \<Rightarrow> bool"
    and belongs :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "earns person \<and> \<not> earns limb"
      "belongs limb person"
      "(\<forall> l p. belongs l p \<longrightarrow> earns p \<longrightarrow> restored l)"
  shows "restored limb \<and> \<not> earns limb"
  using assms by blast

lemma two_residues_from_food_can_differ_in_whether_the_individual_retains_them_for_a_bodily_end:
  fixes waste hair :: "'e"
    and residue kept :: "'e \<Rightarrow> bool"
  assumes "residue waste \<and> residue hair"
      "\<not> kept waste \<and> kept hair"
  shows "\<not> ((\<forall> x y. (residue x \<and> residue y) \<longrightarrow> (kept x \<longleftrightarrow> kept y)))"
  using assms by blast

lemma a_ranking_by_value_for_the_species_cannot_by_itself_determine_a_ranking_by_integrity_of_this_individual:
  fixes seed hair :: "'e"
    and speciesRole individualRole :: "'e \<Rightarrow> bool"
  assumes "speciesRole seed \<and> \<not> individualRole seed"
      "individualRole hair"
  shows "((\<exists> x. individualRole x)) \<and> \<not> ((\<forall> x. speciesRole x \<longrightarrow> individualRole x))"
  using assms by blast

lemma lack_of_sensation_would_exclude_a_part_only_if_every_part_formed_by_the_soul_had_to_sense:
  fixes nail :: "'e"
    and senses participates restored :: "'e \<Rightarrow> bool"
  assumes "\<not> senses nail"
      "(\<forall> x. participates x \<longrightarrow> senses x)"
      "(\<forall> x. restored x \<longrightarrow> participates x)"
  shows "\<not> restored nail"
  using assms by blast

lemma the_promise_about_a_hair_extends_to_the_hair_in_its_stated_scope_under_its_literal_reading:
  fixes hair :: "'e"
    and counted lost :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. counted x \<longrightarrow> \<not> lost x)"
      "counted hair"
  shows "\<not> lost hair"
  using assms by blast

lemma a_requirement_to_restore_appropriate_ornament_covers_hair_and_nails_if_they_are_among_the_appropriate_ornaments:
  fixes hair nail :: "'e"
    and ornament restored :: "'e \<Rightarrow> bool"
  assumes "ornament hair \<and> ornament nail"
      "(\<forall> x. ornament x \<longrightarrow> restored x)"
  shows "restored hair \<and> restored nail"
  using assms by blast

lemma secondary_protection_places_a_part_inside_the_integrity_condition_even_when_it_is_not_a_primary_working_organ:
  fixes nail working :: "'e"
    and protects :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and primary required restored :: "'e \<Rightarrow> bool"
  assumes "protects nail working \<and> primary working"
      "(\<forall> x y. protects x y \<longrightarrow> primary y \<longrightarrow> required x)"
      "(\<forall> x. required x \<longrightarrow> restored x)"
  shows "required nail \<and> restored nail"
  proof -
    have needed: "required nail" using assms(2)[rule_format, of nail working] assms(1) by blast
    with assms(3)[rule_format, of nail] show ?thesis by blast
  qed

lemma a_substance_retained_to_protect_the_body_differs_by_function_from_a_substance_expelled_as_useless:
  fixes retained discarded :: "'e"
    and useful :: "'e \<Rightarrow> bool"
  assumes "useful retained \<and> \<not> useful discarded"
  shows "retained \<noteq> discarded"
  using assms by auto

lemma species_preservation_in_another_individual_and_current_integrity_are_distinct_criteria:
  fixes seed :: "'e"
    and species individual :: "'e \<Rightarrow> bool"
  assumes "species seed \<and> \<not> individual seed"
  shows "\<not> ((\<forall> x. species x \<longrightarrow> individual x))"
  using assms by blast

lemma participation_in_growth_can_witness_formation_by_the_one_soul_without_sensory_operation_in_that_part:
  fixes hair :: "'e"
    and grows senses formedBySoul :: "'e \<Rightarrow> bool"
  assumes "grows hair \<and> \<not> senses hair"
      "(\<forall> x. grows x \<longrightarrow> formedBySoul x)"
  shows "formedBySoul hair \<and> \<not> senses hair"
  using assms by blast

lemma treating_flesh_and_blood_as_physical_substances_in_pauls_exclusion_yields_the_objections_conclusion_about_blood:
  fixes blood :: "'e"
    and fleshOrBlood entersKingdom :: "'e \<Rightarrow> bool"
  assumes "fleshOrBlood blood"
      "(\<forall> x. fleshOrBlood x \<longrightarrow> \<not> entersKingdom x)"
  shows "\<not> entersKingdom blood"
  using assms by blast

lemma absence_of_further_loss_excludes_a_replenishing_function_but_not_every_integrity_function_of_a_humor:
  fixes humor :: "'e"
    and replacesLoss contributes :: "'e \<Rightarrow> bool"
  assumes "\<not> replacesLoss humor \<and> contributes humor"
  shows "\<not> ((\<forall> x. contributes x \<longrightarrow> replacesLoss x))"
  using assms by blast

lemma being_in_potency_to_become_tissue_would_exclude_present_formation_only_if_the_two_predicates_were_incompatible:
  fixes humor :: "'e"
    and canBecomeTissue formed eligible :: "'e \<Rightarrow> bool"
  assumes "canBecomeTissue humor"
      "(\<forall> x. canBecomeTissue x \<longrightarrow> \<not> formed x)"
      "(\<forall> x. eligible x \<longrightarrow> formed x)"
  shows "\<not> eligible humor"
  using assms by blast

lemma the_constitutive_chain_from_humors_through_homogeneous_parts_to_organs_supports_completeness_under_its_own_premises:
  fixes fluid tissue organ :: "'e"
    and constitutes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and included :: "'e \<Rightarrow> bool"
  assumes "constitutes fluid tissue \<and> constitutes tissue organ"
      "included organ"
      "(\<forall> x y. constitutes x y \<longrightarrow> included y \<longrightarrow> included x)"
  shows "included fluid"
  using assms by blast

lemma the_sacramental_premise_supplies_christs_risen_blood_and_the_exemplar_premise_extends_the_conclusion:
  fixes christ rest :: "'e"
    and hasBlood celebrated :: "'e \<Rightarrow> bool"
  assumes "celebrated christ"
      "(\<forall> x. celebrated x \<longrightarrow> hasBlood x)"
      "hasBlood christ \<longrightarrow> hasBlood rest"
  shows "hasBlood christ \<and> hasBlood rest"
  using assms by blast

datatype bodily_moisture_role = Expelled | ForAnother | DeterminateHumor | InTransit | Incorporated
fun retained_moisture :: "bodily_moisture_role \<Rightarrow> bool" where
 "retained_moisture Expelled = False" | "retained_moisture ForAnother = False"
 | "retained_moisture DeterminateHumor = True" | "retained_moisture InTransit = False"
 | "retained_moisture Incorporated = True"
lemma the_medieval_classification_retains_determinate_constituents_and_incorporated_moisture_while_excluding_waste_export_and_transit:
 "retained_moisture r \<longleftrightarrow> r = DeterminateHumor \<or> r = Incorporated"
 by (cases r) simp_all

lemma reading_pauls_exclusion_as_concerning_corruption_can_preserve_the_substance_while_excluding_the_defect:
  fixes blood :: "'e"
    and substance corrupt :: "'e \<Rightarrow> bool"
  assumes "substance blood \<and> \<not> corrupt blood"
  shows "(\<exists> x. substance x \<and> \<not> corrupt x)"
  using assms by blast

lemma a_part_can_testify_to_a_power_and_contribute_to_integrity_without_restoring_an_actual_loss:
  fixes fluid :: "'e"
    and integrity displays repairs :: "'e \<Rightarrow> bool"
  assumes "(integrity fluid \<and> displays fluid) \<and> \<not> repairs fluid"
  shows "\<not> ((\<forall> x. integrity x \<and> displays x \<longrightarrow> repairs x))"
  using assms by blast

lemma potentiality_for_another_form_is_compatible_with_a_determinate_current_form_without_actual_transition:
  fixes part :: "'e"
    and determinate inTransition potential :: "'e \<Rightarrow> bool"
  assumes "determinate part \<and> potential part \<and> \<not> inTransition part"
  shows "((\<exists> x. potential x \<and> determinate x)) \<and> \<not> ((\<forall> x. potential x \<longrightarrow> inTransition x))"
  using assms by blast

end
