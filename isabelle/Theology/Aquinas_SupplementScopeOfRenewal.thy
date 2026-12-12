theory Aquinas_SupplementScopeOfRenewal
  imports Aquinas_SupplementRenewalAndInstrument
begin

lemma a_psalm_predicated_of_every_created_heaven_would_include_the_upper_heavens_under_the_objections_reading:
  fixes upper :: "'e"
    and madeByGod perishes :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. madeByGod x \<longrightarrow> perishes x)"
      "madeByGod upper"
  shows "perishes upper"
  using assms by blast

lemma the_stellar_heavens_enter_the_petrine_argument_only_under_the_suggested_identification_of_its_two_groups:
  fixes petrineHeavens stellar :: "'e"
    and dissolved :: "'e \<Rightarrow> bool"
  assumes "dissolved petrineHeavens"
      "petrineHeavens = stellar"
  shows "dissolved stellar"
  using assms by simp

lemma either_of_two_adequate_obstacles_would_support_the_objections_demand_for_purification:
  fixes upper :: "'e"
    and bearsFault labours requiresCleansing :: "'e \<Rightarrow> bool"
  assumes "bearsFault upper \<or> labours upper"
      "(\<forall> x. (bearsFault x \<or> labours x) \<longrightarrow> requiresCleansing x)"
  shows "requiresCleansing upper"
  using assms by blast

lemma an_action_that_requires_reception_of_a_foreign_impression_cannot_act_where_that_receptivity_is_absent:
  fixes upper :: "'e"
    and takesImpression purgedByElement :: "'e \<Rightarrow> bool"
  assumes "\<not> takesImpression upper"
      "(\<forall> x. purgedByElement x \<longrightarrow> takesImpression x)"
  shows "\<not> purgedByElement upper"
  using assms by blast

lemma the_floods_bound_excludes_a_higher_region_if_the_final_fire_shares_that_bound:
  fixes floodLimit fireLimit upperHeight :: "nat"
  assumes "fireLimit = floodLimit"
      "floodLimit < upperHeight"
  shows "\<not> upperHeight \<le> fireLimit"
  using assms by arith

lemma a_mover_ceasing_to_move_can_remove_the_sole_extrinsic_obstacle_without_a_change_of_intrinsic_substance:
  fixes high :: "'e"
    and movement hasObstacle alteredSubstance :: "'e \<Rightarrow> bool"
  assumes "\<not> movement high"
      "(\<forall> x. hasObstacle x \<longrightarrow> movement x)"
      "\<not> alteredSubstance high"
  shows "\<not> hasObstacle high \<and> \<not> alteredSubstance high"
  using assms by blast

lemma the_end_of_motion_and_the_survival_of_the_heaven_moving_are_compatible_readings_of_perishing:
  fixes high :: "'e"
    and survives moves :: "'e \<Rightarrow> bool"
  assumes "survives high"
      "\<not> moves high"
  shows "\<not> ((\<forall> x. survives x \<longrightarrow> moves x))"
  using assms by blast

lemma the_earlier_flood_reference_restricts_the_later_fire_reference_when_the_passage_preserves_its_subject:
  fixes previous later :: "'e"
    and affectedByFlood aerial :: "'e \<Rightarrow> bool"
  assumes "later = previous"
      "affectedByFlood previous"
      "(\<forall> x. affectedByFlood x \<longrightarrow> aerial x)"
  shows "aerial later"
  using assms by auto

lemma an_expulsion_at_the_moment_of_fault_excludes_a_persisting_local_defilement_under_the_articles_residence_condition:
  fixes departure faultTime :: "nat"
    and persists :: "bool"
  assumes "departure = faultTime"
      "persists \<longrightarrow> faultTime < departure"
  shows "\<not> persists"
  using assms by auto

lemma the_glosss_two_destroyed_elements_would_refute_universal_substantial_survival_if_destroyed_denoted_loss_of_substance:
  fixes first second :: "'e"
    and hasSubstance :: "'e \<Rightarrow> bool"
  assumes "\<not> hasSubstance first \<and> \<not> hasSubstance second"
  shows "\<not> ((\<forall> e. hasSubstance e))"
  using assms by blast

lemma identifying_sea_with_water_in_substance_is_the_step_needed_to_infer_the_absence_of_water_from_the_absence_of_the_sea:
  fixes sea water :: "'e"
    and remains :: "'e \<Rightarrow> bool"
  assumes "\<not> remains sea"
      "sea = water"
  shows "\<not> remains water"
  using assms by auto

lemma assuming_that_every_subject_of_the_action_changes_kind_makes_every_purified_element_change_kind:
  fixes air :: "'e"
    and becomesMaterial changesKind :: "'e \<Rightarrow> bool"
  assumes "becomesMaterial air"
      "(\<forall> x. becomesMaterial x \<longrightarrow> changesKind x)"
  shows "changesKind air"
  using assms by blast

lemma a_unique_maximum_for_individual_nobility_need_not_be_the_maximum_for_the_perfection_of_the_whole:
  fixes single diverse :: "nat"
    and parts whole :: "nat \<Rightarrow> nat"
  assumes "parts diverse < parts single"
      "whole single < whole diverse"
  shows "\<not> ((\<forall> x y. parts x < parts y \<longrightarrow> whole x < whole y))"
  proof
    assume h: "\<forall>x y. parts x < parts y \<longrightarrow> whole x < whole y"
    have "whole diverse < whole single" using h assms(1) by blast
    with assms(2) show False by arith
  qed

lemma passing_of_the_worlds_figure_does_not_imply_passing_of_the_substance_that_its_perfection_requires:
  fixes element :: "'e"
    and passingFigure presentSubstance :: "'e \<Rightarrow> bool"
  assumes "passingFigure element"
      "presentSubstance element"
  shows "(\<exists> x. passingFigure x \<and> presentSubstance x)"
  using assms by blast

lemma preservation_of_substance_in_the_flood_transfers_to_the_final_purgation_only_with_the_particular_analogy_asserted:
  fixes flood finalEvent :: "'e"
    and preservesSubstance :: "'e \<Rightarrow> bool"
  assumes "preservesSubstance flood"
      "preservesSubstance flood \<longrightarrow> preservesSubstance finalEvent"
  shows "preservesSubstance finalEvent"
  using assms by blast

lemma the_perfection_of_a_whole_can_require_distinct_substantial_kinds_and_the_continued_proper_qualities_of_each:
  fixes first second :: "'e"
    and present properQuality :: "'e \<Rightarrow> bool"
    and kind :: "'e \<Rightarrow> nat"
  assumes "present first \<and> present second"
      "kind first \<noteq> kind second"
      "(\<forall> e. present e \<longrightarrow> properQuality e)"
  shows "(properQuality first \<and> properQuality second) \<and> \<not> ((\<forall> e. present e \<longrightarrow> kind e = kind first))"
  proof -
    have a: "properQuality first" using assms(3)[rule_format, of first] assms(1) by blast
    have b: "properQuality second" using assms(3)[rule_format, of second] assms(1) by blast
    have no: "\<not> (\<forall>e. present e \<longrightarrow> kind e = kind first)" using assms(1,2) by auto
    from a b no show ?thesis by blast
  qed

lemma the_pair_ranked_highest_by_active_quality_can_differ_from_the_pair_ranked_highest_by_variation_of_motion:
  fixes fire water air :: "'e"
    and firstCriterion secondCriterion :: "'e \<Rightarrow> bool"
  assumes "firstCriterion fire \<and> firstCriterion water"
      "secondCriterion air \<and> secondCriterion water"
      "\<not> secondCriterion fire"
  shows "((\<exists> x. firstCriterion x \<and> secondCriterion x)) \<and> \<not> ((\<forall> x. firstCriterion x \<longrightarrow> secondCriterion x))"
  using assms by blast

lemma loss_of_the_seas_waves_and_saltiness_does_not_entail_loss_of_the_substance_of_its_water:
  fixes earlier later :: "'e"
    and water waves salt :: "'e \<Rightarrow> bool"
  assumes "water earlier \<and> water later"
      "waves earlier \<and> salt earlier"
      "\<not> waves later \<and> \<not> salt later"
  shows "((\<exists> x. water x \<and> \<not> (waves x \<or> salt x))) \<and> ((\<exists> x. water x \<and> waves x \<and> salt x))"
  using assms by blast

lemma the_recovery_of_its_previous_condition_presupposes_a_persisting_subject_in_the_articles_iron_example:
  fixes iron :: "'e"
    and heated recovers kindPersists :: "'e \<Rightarrow> bool"
  assumes "heated iron \<and> recovers iron"
      "(\<forall> x. recovers x \<longrightarrow> kindPersists x)"
  shows "(\<exists> x. heated x \<and> kindPersists x)"
  using assms by blast

lemma a_gain_for_each_isolated_part_is_compatible_with_a_loss_for_the_universe_through_uniformity:
  fixes individualBefore individualAfter commonBefore commonAfter :: "nat"
  assumes "individualBefore < individualAfter"
      "commonAfter < commonBefore"
  shows "individualBefore < individualAfter \<and> \<not> commonBefore \<le> commonAfter"
  using assms by arith

lemma under_the_flood_bound_the_ordinary_sphere_of_fire_is_outside_the_purified_extent:
  fixes limit sphere :: "nat"
  assumes "limit < sphere"
  shows "\<not> sphere \<le> limit"
  using assms by arith

lemma certainty_about_air_and_earth_and_uncertainty_about_water_do_not_yield_certainty_about_every_element:
  fixes air earth water :: "'e"
    and certain :: "'e \<Rightarrow> bool"
  assumes "certain air \<and> certain earth"
      "\<not> certain water"
  shows "(certain air \<and> certain earth) \<and> \<not> ((\<forall> e. certain e))"
  using assms by blast

lemma a_permanently_defiled_place_is_a_counterexample_to_cleanliness_at_every_place:
  fixes place :: "'e"
    and withinElements defiled :: "'e \<Rightarrow> bool"
  assumes "withinElements place"
      "defiled place"
  shows "\<not> ((\<forall> x. withinElements x \<longrightarrow> \<not> defiled x))"
  using assms by blast

lemma a_place_beyond_the_proposed_extent_can_belong_to_earth_without_belonging_to_the_area_reached:
  fixes paradise :: "'e"
    and earthly reached :: "'e \<Rightarrow> bool"
  assumes "earthly paradise \<and> \<not> reached paradise"
  shows "\<not> ((\<forall> x. earthly x \<longrightarrow> reached x))"
  using assms by blast

lemma a_statement_about_each_represented_kind_does_not_require_reaching_every_part_of_every_kind:
  fixes lower higher :: "'e"
    and kind :: "'e \<Rightarrow> nat"
    and reached :: "'e \<Rightarrow> bool"
  assumes "kind lower = kind higher"
      "reached lower \<and> \<not> reached higher"
  shows "((\<exists> x. kind x = kind higher \<and> reached x)) \<and> \<not> ((\<forall> x. kind x = kind higher \<longrightarrow> reached x))"
  using assms by blast

lemma the_shared_flood_extent_and_the_strictly_higher_top_of_the_elements_exclude_the_claim_that_every_region_is_reached:
  fixes floodLimit fireLimit elementalTop :: "nat"
    and reached :: "nat \<Rightarrow> bool"
  assumes "(\<forall> height. reached height \<longrightarrow> height \<le> fireLimit)"
      "fireLimit = floodLimit"
      "floodLimit < elementalTop"
  shows "\<not> reached elementalTop \<and> \<not> ((\<forall> height. height \<le> elementalTop \<longrightarrow> reached height))"
  proof -
    have outside: "\<not> reached elementalTop" using assms(1)[rule_format, of elementalTop] assms(2,3) by auto
    then show ?thesis by blast
  qed

lemma a_capacity_to_clean_in_one_respect_does_not_confer_a_capacity_for_the_articles_final_goal:
  fixes water :: "'e"
    and ordinary finalFitness :: "'e \<Rightarrow> bool"
  assumes "ordinary water \<and> \<not> finalFitness water"
  shows "\<not> ((\<forall> x. ordinary x \<longrightarrow> finalFitness x))"
  using assms by blast

lemma removal_from_one_habitation_can_leave_the_removed_condition_at_a_different_destination:
  fixes abode destination :: "'e"
    and holdsRefuse :: "'e \<Rightarrow> bool"
  assumes "\<not> holdsRefuse abode \<and> holdsRefuse destination"
  shows "abode \<noteq> destination \<and> \<not> ((\<forall> x. \<not> holdsRefuse x))"
  using assms by auto

lemma an_offense_occurring_at_a_place_does_not_entail_its_becoming_a_residence_of_offenders:
  fixes garden :: "'e"
    and occurred homeOfOffenders :: "'e \<Rightarrow> bool"
  assumes "occurred garden"
      "\<not> homeOfOffenders garden"
  shows "\<not> ((\<forall> x. occurred x \<longrightarrow> homeOfOffenders x))"
  using assms by blast

end
