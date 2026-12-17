theory Aquinas_SupplementKindsAndUnknownCircumstances
  imports Aquinas_SupplementVisibilityAndBodilyAgency Lombard_Resurrection_Memory_And_Suffrages_Arguments
begin

lemma known_and_unknown_characteristics_distinguish_species_only_if_they_are_the_specific_nature_itself:
  fixes ordinary finalFire :: "'kind"
    and known :: "'kind \<Rightarrow> bool"
    and species :: "'kind \<Rightarrow> nat"
  assumes "known ordinary \<and> \<not> known finalFire"
    "\<forall> x y. species x = species y \<longrightarrow> known x \<longrightarrow> known y"
  shows "species ordinary \<noteq> species finalFire"
  using assms by auto

lemma a_difference_in_required_fuel_separates_species_only_on_an_invariance_assumption:
  fixes domestic finalFire :: "'kind"
    and sameSpecies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and needsFuel :: "'kind \<Rightarrow> bool"
  assumes "needsFuel domestic \<and> \<not> needsFuel finalFire"
    "\<forall> x y. sameSpecies x y \<longrightarrow> needsFuel x \<longrightarrow> needsFuel y"
  shows "\<not> sameSpecies domestic finalFire"
  using assms by auto

lemma corruptibility_and_permanence_distinguish_species_if_corruptibility_is_invariant_within_the_species:
  fixes thisFire thatFire :: "'kind"
    and species :: "'kind \<Rightarrow> nat"
    and corruptible :: "'kind \<Rightarrow> bool"
  assumes "corruptible thisFire \<and> \<not> corruptible thatFire"
    "\<forall> x y. species x = species y \<longrightarrow> corruptible x \<longrightarrow> corruptible y"
  shows "species thisFire \<noteq> species thatFire"
  using assms by auto

lemma a_dark_instance_would_fall_outside_the_species_only_if_luminosity_were_unconditional:
  fixes darkInstance :: "'kind"
    and fire luminous :: "'kind \<Rightarrow> bool"
  assumes "\<not> luminous darkInstance"
    "\<forall> k. fire k \<longrightarrow> luminous k"
  shows "\<not> fire darkInstance"
  using assms by auto

lemma an_analogical_extension_of_aristotles_water_example_identifies_the_species_of_two_fires:
  fixes ordinary finalFire :: "'kind"
    and isFire :: "'kind \<Rightarrow> bool"
    and species :: "'kind \<Rightarrow> nat"
  assumes "isFire ordinary \<and> isFire finalFire"
    "\<forall> x y. isFire x \<longrightarrow> isFire y \<longrightarrow> species x = species y"
  shows "species ordinary = species finalFire"
  using assms by auto

lemma a_principle_of_correspondence_by_sensible_instruments_does_not_require_numerical_identity_of_every_instance:
  fixes instrument counterpart :: "'kind"
    and sensible :: "'kind \<Rightarrow> bool"
    and corresponds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sensible instrument \<and> corresponds instrument counterpart"
    "\<forall> x y. sensible x \<longrightarrow> corresponds x y \<longrightarrow> sensible y"
  shows "sensible counterpart"
  using assms by auto

lemma a_common_fire_nature_does_not_fix_the_matter_in_which_its_instances_are_found:
  fixes proper ordinary :: "'kind"
    and fire admixed :: "'kind \<Rightarrow> bool"
  assumes "fire proper \<and> fire ordinary"
    "\<not> admixed proper \<and> admixed ordinary"
  shows "proper \<noteq> ordinary \<and> fire proper \<and> fire ordinary"
  using pure_and_admixed_instances_can_differ_while_both_fall_under_the_name_fire[where proper=proper and household=ordinary and fire=fire and admixed=admixed, OF assms] .

lemma ignorance_of_substrate_and_knowledge_of_nature_can_be_consistent_with_two_distinct_objects_of_knowledge:
  fixes nature substrate :: "'kind"
    and known :: "'kind \<Rightarrow> bool"
  assumes "known nature \<and> \<not> known substrate"
  shows "nature \<noteq> substrate"
  using assms by auto

lemma a_disjunction_of_two_natural_material_conditions_can_remove_the_need_for_human_kindling_without_selecting_either_condition:
  fixes properMatter intrinsicOther humanKindling :: "bool"
  assumes "properMatter \<or> intrinsicOther"
    "properMatter \<longrightarrow> \<not> humanKindling"
    "intrinsicOther \<longrightarrow> \<not> humanKindling"
  shows "\<not> humanKindling"
  using assms by auto

lemma one_bodily_species_under_two_different_orders_is_a_counterexample_to_invariance_of_corruptibility:
  fixes before after :: "'kind"
    and species :: "'kind \<Rightarrow> nat"
    and corruptible :: "'kind \<Rightarrow> bool"
  assumes "species before = species after"
    "corruptible before \<and> \<not> corruptible after"
  shows "\<not> (\<forall> x y. species x = species y \<longrightarrow> corruptible x \<longrightarrow> corruptible y)"
  using assms by auto

lemma one_nonluminous_instance_in_the_elemental_theory_blocks_luminosity_as_an_exceptionless_species_test:
  fixes obscured :: "'kind"
    and fire shinesVisibly :: "'kind \<Rightarrow> bool"
  assumes "fire obscured \<and> \<not> shinesVisibly obscured"
  shows "\<not> (\<forall> k. fire k \<longrightarrow> shinesVisibly k)"
  using assms by auto

lemma being_outside_the_inhabited_world_entails_being_outside_the_universe_only_if_world_has_the_broader_scope:
  fixes site :: "'kind"
    and underEarth inUniverse :: "'kind \<Rightarrow> bool"
  assumes "\<not> inUniverse site"
    "\<forall> k. underEarth k \<longrightarrow> inUniverse k"
  shows "\<not> underEarth site"
  using assms by auto

lemma the_objection_against_a_permanent_underground_fire_requires_two_premises_of_elemental_physics:
  fixes underground forced everlasting :: "bool"
  assumes "underground \<longrightarrow> forced"
    "forced \<longrightarrow> \<not> everlasting"
    "everlasting"
  shows "\<not> underground"
  using assms by auto

lemma a_capacity_objection_needs_a_bound_on_the_cavity_as_well_as_a_lower_bound_on_the_required_volume:
  fixes available required :: "nat"
    and holdsAll :: "bool"
  assumes "available < required"
    "holdsAll \<longrightarrow> required \<le> available"
  shows "\<not> holdsAll"
  using assms by auto

lemma the_objection_from_wisdom_to_the_site_of_punishment_requires_a_premise_preserving_the_site_of_wrongdoing:
  fixes offenseSite penaltySite :: "'kind"
    and above :: "'kind \<Rightarrow> bool"
  assumes "above offenseSite"
    "penaltySite = offenseSite"
  shows "above penaltySite"
  using assms by auto

lemma reading_isaiahs_below_as_a_spatial_relation_supports_the_proposed_location:
  fixes place :: "'kind"
    and calledBelow underEarth :: "'kind \<Rightarrow> bool"
  assumes "calledBelow place"
    "\<forall> k. calledBelow k \<longrightarrow> underEarth k"
  shows "underEarth place"
  using assms by auto

lemma gregorys_absence_of_an_objection_supports_admissibility_on_a_weaker_standard_than_demonstration:
  fixes blocked admissible demonstrated :: "bool"
  assumes "\<not> blocked"
    "\<not> blocked \<longrightarrow> admissible"
    "\<not> demonstrated"
  shows "admissible \<and> \<not> demonstrated"
  using assms by auto

lemma a_heart_image_yields_a_central_location_only_if_the_analogy_preserves_the_relation_to_a_whole:
  fixes heart site :: "'kind"
    and central :: "'kind \<Rightarrow> bool"
    and imageOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "central heart"
    "imageOf site heart"
    "\<forall> x y. imageOf x y \<longrightarrow> central y \<longrightarrow> central x"
  shows "central site"
  using assms by auto

lemma the_difference_between_a_fitting_location_and_certain_knowledge_is_kept_after_more_than_one_reason_for_fittingness:
  fixes underEarth :: "'kind"
    and favored known :: "'kind \<Rightarrow> bool"
  assumes "favored underEarth"
    "\<not> known underEarth"
  shows "favored underEarth \<and> \<not> (\<forall> k. favored k \<longrightarrow> known k)"
  using a_spatial_interpretation_can_be_preferred_without_certain_knowledge[where location=underEarth and preferredInterpretation=favored and certain=known, OF assms] assms(1) by blast

lemma exclusion_from_the_inhabited_world_is_compatible_with_inclusion_in_the_universe:
  fixes site :: "'kind"
    and humanWorld inCosmos :: "'kind \<Rightarrow> bool"
  assumes "inCosmos site \<and> \<not> humanWorld site"
  shows "\<not> (\<forall> k. \<not> humanWorld k \<longrightarrow> \<not> inCosmos k)"
  using assms by auto

lemma a_rule_excluding_permanence_outside_natural_place_can_be_limited_to_the_existing_order_of_change:
  fixes ordinaryOrder displaced permanent :: "bool"
  assumes "ordinaryOrder \<longrightarrow> displaced \<longrightarrow> \<not> permanent"
    "displaced \<and> permanent"
  shows "\<not> ordinaryOrder"
  using assms by auto

lemma the_premise_of_sufficient_capacity_is_consistent_with_any_fixed_finite_number_of_occupants:
  fixes count perPerson :: "nat"
  shows "\<exists>capacity::nat. count * perPerson \<le> capacity"
  by (rule exI[where x="count*perPerson"], simp)

lemma preserving_the_principal_instruments_of_an_act_does_not_impose_an_equal_site_on_its_penalty:
  fixes offense penalty :: "'kind"
    and instrument site :: "'kind \<Rightarrow> nat"
  assumes "instrument offense = instrument penalty"
    "site offense \<noteq> site penalty"
  shows "\<not> (\<forall> x y. instrument x = instrument y \<longrightarrow> site x = site y)"
  using assms by auto

lemma the_masters_reservation_on_certain_knowledge_allows_the_underground_site_to_remain_the_more_fitting_reading:
  fixes hearer :: "'person" and underEarth :: "'site"
    and knowsFire knowsLocation knowsKind specialDisclosure :: "'person \<Rightarrow> bool"
    and favored certain :: "'site \<Rightarrow> bool"
  assumes testimony: "knowsFire hearer"
    and ordinary: "\<not> specialDisclosure hearer"
    and place: "\<forall>p. knowsLocation p \<longrightarrow> specialDisclosure p"
    and kind: "\<forall>p. knowsKind p \<longrightarrow> specialDisclosure p"
    and identification: "\<forall>site. certain site \<longrightarrow> knowsLocation hearer"
    and grounds: "favored underEarth"
  shows "(knowsFire hearer \<and> \<not> knowsKind hearer) \<and>
         (favored underEarth \<and> \<not> certain underEarth) \<and>
         \<not> (\<forall>site. favored site \<longrightarrow> certain site)"
proof -
  have reservation: "knowsFire hearer \<and> \<not> knowsLocation hearer \<and> \<not> knowsKind hearer"
    using certainty_that_eternal_fire_is_revealed_does_not_by_itself_supply_knowledge_of_its_location_or_kind[where hearer=hearer and knowsFire=knowsFire and knowsLocation=knowsLocation and knowsKind=knowsKind and specialDisclosure=specialDisclosure, OF testimony ordinary place kind] by blast
  have unconfirmed: "\<not> certain underEarth" using identification reservation by blast
  have site_result: "favored underEarth \<and> \<not> (\<forall>site. favored site \<longrightarrow> certain site)"
    by (rule the_difference_between_a_fitting_location_and_certain_knowledge_is_kept_after_more_than_one_reason_for_fittingness[where underEarth=underEarth and favored=favored and known=certain, OF grounds unconfirmed])
  show ?thesis using site_result reservation unconfirmed by blast
qed

end
