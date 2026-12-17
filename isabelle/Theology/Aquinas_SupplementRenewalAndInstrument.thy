theory Aquinas_SupplementRenewalAndInstrument
  imports Aquinas_SupplementSignsAndExpectation
begin

lemma universal_creaturely_goodness_would_exclude_purification_only_if_every_candidate_were_intrinsically_evil:
  fixes element :: "'e"
    and good needsPurification :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. good x)"
      "(\<forall> x. needsPurification x \<longrightarrow> \<not> good x)"
  shows "\<not> needsPurification element"
  using assms by blast

lemma the_exclusion_of_fault_from_elements_eliminates_only_a_purification_whose_object_is_the_elements_own_fault:
  fixes element :: "'e"
    and bearsFault needsExpiation :: "'e \<Rightarrow> bool"
  assumes "\<not> bearsFault element"
      "(\<forall> x. needsExpiation x \<longrightarrow> bearsFault x)"
  shows "\<not> needsExpiation element"
  using assms by blast

lemma removal_of_a_constituent_ranked_higher_on_the_objectors_single_scale_counts_as_loss_on_that_scale:
  fixes simple mixed :: "nat"
  assumes "simple < mixed"
  shows "\<not> mixed \<le> simple"
  using assms by arith

lemma the_new_heaven_and_earth_require_a_prior_purification_under_the_authors_proposed_condition_for_renewal:
  fixes earth heaven :: "'e"
    and renewed purified :: "'e \<Rightarrow> bool"
  assumes "renewed earth \<and> renewed heaven"
      "(\<forall> x. renewed x \<longrightarrow> purified x)"
  shows "purified earth \<and> purified heaven"
  using assms by blast

lemma the_gloss_on_pauls_passing_figure_assigns_the_passing_to_a_specific_mode:
  fixes presentFigure :: "'e"
    and passesInConflagration passes :: "'e \<Rightarrow> bool"
  assumes "passesInConflagration presentFigure"
      "(\<forall> x. passesInConflagration x \<longrightarrow> passes x)"
  shows "passes presentFigure"
  using assms by blast

lemma a_final_state_that_excludes_both_corruption_and_unsuitability_requires_the_removal_of_each_existing_obstacle:
  fixes earlier renewed :: "'e"
    and corruption unsuitable ready :: "'e \<Rightarrow> bool"
  assumes "corruption earlier \<and> unsuitable earlier"
      "ready renewed"
      "(\<forall> x. ready x \<longrightarrow> \<not> corruption x \<and> \<not> unsuitable x)"
  shows "(corruption earlier \<and> \<not> corruption renewed) \<and> (unsuitable earlier \<and> \<not> unsuitable renewed)"
  using assms by blast

lemma a_good_component_can_be_unsuitable_for_another_good_whole_without_either_being_an_evil_substance:
  fixes part whole :: "'e"
    and good :: "'e \<Rightarrow> bool"
    and fits :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "good part \<and> good whole"
      "\<not> fits part whole"
  shows "\<not> ((\<forall> p w. good p \<longrightarrow> good w \<longrightarrow> fits p w))"
  using assms by blast

lemma a_site_can_acquire_disqualification_from_anothers_fault_without_acquiring_culpability:
  fixes person site :: "'e"
    and culpable disqualified :: "'e \<Rightarrow> bool"
    and occursAt :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "culpable person \<and> occursAt person site"
      "(\<forall> p s. culpable p \<longrightarrow> occursAt p s \<longrightarrow> disqualified s)"
      "\<not> culpable site"
  shows "disqualified site \<and> \<not> culpable site"
  using assms by blast

lemma opposite_rankings_by_species_and_by_duration_preclude_a_single_ranking_that_agrees_with_both:
  fixes simple mixed :: "'e"
    and species duration :: "'e \<Rightarrow> nat"
  assumes "species simple < species mixed"
      "duration mixed < duration simple"
  shows "\<not> ((\<forall> x y. species x < species y \<longrightarrow> duration x < duration y))"
  proof
    assume h: "\<forall>x y. species x < species y \<longrightarrow> duration x < duration y"
    have "duration simple < duration mixed" using h assms(1) by blast
    with assms(2) show False by arith
  qed

lemma irreflexivity_rules_out_a_token_purifying_itself_without_ruling_out_a_second_token_of_its_kind:
  fixes purifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and one other :: "'e"
  assumes "(\<forall> x. \<not> purifies x x)"
      "purifies one other"
  shows "one \<noteq> other"
  using assms by auto

lemma a_thing_cleansed_with_water_and_not_preserved_by_fire_is_a_counterexample_to_universal_preservation_by_fire:
  fixes vessel :: "'e"
    and washed survivesFire :: "'e \<Rightarrow> bool"
  assumes "washed vessel \<and> \<not> survivesFire vessel"
  shows "\<not> ((\<forall> x. washed x \<longrightarrow> survivesFire x))"
  using assms by blast

lemma sole_authorship_of_forms_at_creation_excludes_a_creature_as_originator_without_excluding_it_as_a_later_minister:
  fixes creator servant :: "'e"
    and givesForms :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. givesForms x \<longrightarrow> x = creator)"
      "servant \<noteq> creator"
  shows "\<not> givesForms servant"
  using assms by blast

lemma the_psalms_fire_and_summons_to_judgment_are_read_of_one_occasion_only_under_the_contextual_identification:
  fixes fireScene judicialScene :: "'e"
    and mentionsFire summons :: "'e \<Rightarrow> bool"
  assumes "mentionsFire fireScene \<and> summons judicialScene"
      "fireScene = judicialScene"
  shows "mentionsFire judicialScene \<and> summons judicialScene"
  using assms by blast

lemma the_elemental_dissolution_in_second_peter_supplies_an_instance_of_the_fire_described_in_the_prophecy:
  fixes elements :: "'e"
    and dissolvesInHeat :: "'e \<Rightarrow> bool"
  assumes "dissolvesInHeat elements"
  shows "(\<exists> x. dissolvesInHeat x)"
  using assms by blast

lemma the_proposed_medium_meets_each_of_the_three_requirements_by_distinct_properties_attributed_to_it_in_the_article:
  fixes fire :: "'e"
    and bright resistsMixture remoteFromUse fitsGlory separates lessAffected :: "'e \<Rightarrow> bool"
  assumes "bright fire \<and> resistsMixture fire \<and> remoteFromUse fire"
      "(\<forall> x. bright x \<longrightarrow> fitsGlory x)"
      "(\<forall> x. resistsMixture x \<longrightarrow> separates x)"
      "(\<forall> x. remoteFromUse x \<longrightarrow> lessAffected x)"
  shows "fitsGlory fire \<and> separates fire \<and> lessAffected fire"
  using assms by blast

lemma pure_and_admixed_instances_can_differ_while_both_fall_under_the_name_fire:
  fixes proper household :: "'e"
    and fire admixed :: "'e \<Rightarrow> bool"
  assumes "fire proper \<and> fire household"
      "\<not> admixed proper \<and> admixed household"
  shows "proper \<noteq> household \<and> fire proper \<and> fire household"
  using assms by auto

lemma an_instrument_that_serves_one_purpose_of_an_earlier_purification_can_fail_to_serve_the_additional_purpose_of_a_later_one:
  fixes water fire :: "'e"
    and addressesFault separatesMixture :: "'e \<Rightarrow> bool"
  assumes "addressesFault water"
      "\<not> separatesMixture water"
      "addressesFault fire \<and> separatesMixture fire"
  shows "(addressesFault water \<and> \<not> (addressesFault water \<and> separatesMixture water)) \<and> (addressesFault fire \<and> separatesMixture fire)"
  using assms by blast

lemma an_agent_can_restore_an_existing_form_without_belonging_to_the_class_that_originally_confers_forms:
  fixes createdAgent :: "'e"
    and restores originates :: "'e \<Rightarrow> bool"
  assumes "restores createdAgent"
      "\<not> originates createdAgent"
  shows "\<not> ((\<forall> x. restores x \<longrightarrow> originates x))"
  using assms by blast

lemma a_destructive_relation_can_be_irreflexive_while_relating_two_objects_of_one_species:
  fixes greater lesser :: "'e"
    and destroys :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and kind :: "'e \<Rightarrow> nat"
  assumes "destroys greater lesser"
      "(\<forall> x. \<not> destroys x x)"
      "kind greater = kind lesser"
  shows "greater \<noteq> lesser \<and> kind greater = kind lesser"
  using assms by auto

lemma difference_of_observed_operation_entails_difference_of_species_only_if_the_power_is_necessary_within_each_species:
  fixes ordinary finalFire :: "'e"
    and power :: "'e \<Rightarrow> bool"
    and kind :: "'e \<Rightarrow> nat"
  assumes "\<not> power ordinary \<and> power finalFire"
      "(\<forall> x y. kind x = kind y \<longrightarrow> (power x \<longleftrightarrow> power y))"
  shows "kind ordinary \<noteq> kind finalFire"
  using assms by blast

lemma different_movements_entail_different_kinds_only_if_every_movement_follows_species_alone:
  fixes common finalFire :: "'e"
    and kind movement :: "'e \<Rightarrow> nat"
  assumes "movement common \<noteq> movement finalFire"
      "(\<forall> x y. kind x = kind y \<longrightarrow> movement x = movement y)"
  shows "kind common \<noteq> kind finalFire"
  using assms by blast

lemma augustines_language_of_worldly_fires_supports_the_stated_kind_under_the_glosss_reading:
  fixes conflagration :: "'e"
    and worldly ordinaryKind :: "'e \<Rightarrow> bool"
  assumes "worldly conflagration"
      "(\<forall> x. worldly x \<longrightarrow> ordinaryKind x)"
  shows "ordinaryKind conflagration"
  using assms by blast

lemma the_comparison_of_flood_and_conflagration_needs_a_premise_transferring_natural_kind_across_the_analogy:
  fixes flood finalEvent :: "'e"
    and hasOrdinaryMedium :: "'e \<Rightarrow> bool"
    and parallel :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "hasOrdinaryMedium flood"
      "parallel flood finalEvent"
      "(\<forall> x y. parallel x y \<longrightarrow> hasOrdinaryMedium x \<longrightarrow> hasOrdinaryMedium y)"
  shows "hasOrdinaryMedium finalEvent"
  using assms by blast

lemma incompatibility_with_a_publicly_computable_date_excludes_the_proposed_regular_astronomical_cause_without_changing_the_kind_of_the_medium:
  fixes finalEvent :: "'e"
    and regularAstronomical computableDate ordinaryMedium :: "'e \<Rightarrow> bool"
  assumes "(\<forall> e. regularAstronomical e \<longrightarrow> computableDate e)"
      "\<not> computableDate finalEvent"
      "ordinaryMedium finalEvent"
  shows "\<not> regularAstronomical finalEvent \<and> ordinaryMedium finalEvent"
  using assms by blast

lemma one_instance_can_take_away_the_material_support_of_another_without_changing_their_common_species:
  fixes stronger weaker :: "'e"
    and kind :: "'e \<Rightarrow> nat"
    and losesFuel ceases :: "'e \<Rightarrow> bool"
  assumes "kind stronger = kind weaker"
      "losesFuel weaker"
      "(\<forall> x. losesFuel x \<longrightarrow> ceases x)"
  shows "kind stronger = kind weaker \<and> ceases weaker"
  using assms by blast

lemma a_received_capacity_breaks_the_inference_from_every_different_operation_to_a_different_essence:
  fixes hotWater coldWater :: "'e"
    and kind :: "'e \<Rightarrow> nat"
    and heats :: "'e \<Rightarrow> bool"
  assumes "kind hotWater = kind coldWater"
      "heats hotWater \<and> \<not> heats coldWater"
  shows "\<not> ((\<forall> x y. kind x = kind y \<longrightarrow> (heats x \<longleftrightarrow> heats y)))"
  using assms by blast

lemma spatial_direction_can_vary_with_the_material_acting_as_patient_without_a_change_in_nature:
  fixes first second :: "'e"
    and kind position direction :: "'e \<Rightarrow> nat"
  assumes "kind first = kind second"
      "(\<forall> x. direction x = position x)"
      "position first \<noteq> position second"
  shows "kind first = kind second \<and> direction first \<noteq> direction second"
  using assms by metis

end
