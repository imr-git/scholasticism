theory Aquinas_SupplementTheMatterOfAnointing
  imports Aquinas_SupplementTheSignOfAnointing
begin

lemma balsam_would_be_preferred_if_the_material_sign_had_to_represent_terminal_incorruption:
  fixes chrism oil :: "'e"
    and glory :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and preferred :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "signifies chrism glory"
      "\<not> signifies oil glory"
      "(\<forall> x y. signifies x glory \<longrightarrow> \<not> signifies y glory \<longrightarrow> preferred x y)"
  shows "preferred chrism oil"
  using assms by blast

lemma the_samaritans_use_of_wine_yields_a_candidate_sign_if_general_spiritual_medicine_is_the_only_requirement:
  fixes wine :: "'e"
    and figuredHealing candidate :: "'e \<Rightarrow> bool"
  assumes "figuredHealing wine"
      "(\<forall> x. figuredHealing x \<longrightarrow> candidate x)"
  shows "(\<exists> x. x = wine \<and> candidate x)"
  using assms by blast

lemma a_missing_local_crop_excludes_the_material_only_if_a_common_remedy_requires_local_growth_everywhere:
  fixes oil :: "'e"
    and region :: "'f"
    and growsIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and commonRemedy appropriate :: "'e \<Rightarrow> bool"
  assumes "\<not> growsIn oil region"
      "(\<forall> x. commonRemedy x \<longrightarrow> (\<forall> y. growsIn x y))"
      "(\<forall> x. appropriate x \<longrightarrow> commonRemedy x)"
  shows "\<not> appropriate oil"
  using assms by blast

lemma the_specific_name_of_the_matter_follows_by_taking_oil_in_its_primary_sense_in_james:
  fixes prescribed olive :: "'e"
    and calledOilPrimarily :: "'e \<Rightarrow> bool"
  assumes "calledOilPrimarily prescribed"
      "(\<forall> x. calledOilPrimarily x \<longrightarrow> x = olive)"
  shows "prescribed = olive"
  using assms by blast

lemma isaiahs_wound_image_supports_material_fitness_under_the_analogy_of_spiritual_healing:
  fixes oil :: "'e"
    and signifiesTendingWounds aptForSpiritualHealing :: "'e \<Rightarrow> bool"
  assumes "signifiesTendingWounds oil"
      "(\<forall> x. signifiesTendingWounds x \<longrightarrow> aptForSpiritualHealing x)"
  shows "(\<exists> x. signifiesTendingWounds x \<and> aptForSpiritualHealing x)"
  using assms by blast

lemma an_uncontained_final_end_creates_no_necessity_to_include_in_the_matter_a_sign_of_that_end:
  fixes glory :: "'e"
    and containedEffect mustBeMarkedByMatter :: "'e \<Rightarrow> bool"
  assumes "\<not> containedEffect glory"
      "(\<forall> x. mustBeMarkedByMatter x \<longrightarrow> containedEffect x)"
  shows "\<not> mustBeMarkedByMatter glory"
  using assms by blast

lemma healing_by_stinging_and_healing_by_soothing_distinguish_two_remedies_with_one_general_effect:
  fixes oil wine :: "'e"
    and heals soothes :: "'e \<Rightarrow> bool"
  assumes "heals wine \<and> heals oil"
      "\<not> soothes wine \<and> soothes oil"
  shows "wine \<noteq> oil \<and> (\<exists> x y. heals x \<and> heals y \<and> \<not> soothes x \<and> soothes y)"
  using assms by metis

lemma transport_can_supply_a_region_without_olive_trees_and_absolute_necessity_is_a_separate_claim:
  fixes oil :: "'e"
    and region :: "'f"
    and growsIn canDeliver :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and possibleSalvationWithout :: "'e \<Rightarrow> bool"
  assumes "\<not> growsIn oil region"
      "canDeliver oil region"
      "possibleSalvationWithout oil"
  shows "\<not> ((\<forall> x y. canDeliver x y \<longrightarrow> growsIn x y)) \<and> possibleSalvationWithout oil"
  using assms by blast

lemma blessing_in_use_excludes_an_additional_blessing_only_under_an_exclusivity_premise:
  fixes rite :: "'e"
    and consecratedInUse requiresPriorBlessing :: "'e \<Rightarrow> bool"
  assumes "consecratedInUse rite"
      "(\<forall> x. consecratedInUse x \<longrightarrow> \<not> requiresPriorBlessing x)"
  shows "\<not> requiresPriorBlessing rite"
  using assms by blast

lemma natural_signification_and_instituted_efficacy_exclude_a_blessing_only_if_they_suffice_for_this_individual_matter:
  fixes oil :: "'e"
    and naturalSign hasInstitution requiresBlessing :: "'e \<Rightarrow> bool"
  assumes "naturalSign oil"
      "hasInstitution oil"
      "(\<forall> x. naturalSign x \<longrightarrow> hasInstitution x \<longrightarrow> \<not> requiresBlessing x)"
  shows "\<not> requiresBlessing oil"
  using assms by blast

lemma baptisms_greater_perfection_would_remove_the_requirement_only_if_material_prerequisites_increase_with_perfection:
  fixes baptism anointing :: "'e"
    and greater :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and priorBlessing :: "'e \<Rightarrow> bool"
  assumes "greater baptism anointing"
      "\<not> priorBlessing baptism"
      "(\<forall> x y. greater x y \<longrightarrow> priorBlessing y \<longrightarrow> priorBlessing x)"
  shows "\<not> priorBlessing anointing"
  using assms by blast

lemma the_preconsecration_of_oil_follows_from_a_rule_for_the_class_of_sacramental_anointings:
  fixes rite :: "'e"
    and sacramentalAnointing requiresBlessedMatter :: "'e \<Rightarrow> bool"
  assumes "sacramentalAnointing rite"
      "(\<forall> x. sacramentalAnointing x \<longrightarrow> requiresBlessedMatter x)"
  shows "requiresBlessedMatter rite"
  using assms by blast

lemma distinct_instrumental_stages_allow_blessing_in_preparation_and_blessing_in_operation:
  fixes making applying :: "'e"
    and receivesEfficacy :: "'e \<Rightarrow> bool"
  assumes "making \<noteq> applying"
      "receivesEfficacy making"
      "receivesEfficacy applying"
  shows "\<not> ((\<forall> x y. receivesEfficacy x \<longrightarrow> receivesEfficacy y \<longrightarrow> x = y))"
  using assms by blast

lemma divine_institution_can_ground_the_effect_while_blessing_applies_it_to_this_particular_matter:
  fixes rite :: "'e"
    and oil :: "'f"
    and efficacyByInstitution :: "'e \<Rightarrow> bool"
    and blessingOf appliesEfficacy :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "efficacyByInstitution rite"
      "blessingOf rite oil"
      "(\<forall> x y. efficacyByInstitution x \<longrightarrow> blessingOf x y \<longrightarrow> appliesEfficacy x y)"
  shows "efficacyByInstitution rite \<and> appliesEfficacy rite oil"
  using assms by blast

lemma a_priests_power_over_the_eucharistic_matter_transfers_only_if_consecrating_powers_follow_dignity_of_matter:
  fixes eucharist oil :: "'e"
    and higher :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and priestConsecrates :: "'e \<Rightarrow> bool"
  assumes "priestConsecrates eucharist"
      "higher eucharist oil"
      "(\<forall> x y. higher x y \<longrightarrow> priestConsecrates x \<longrightarrow> priestConsecrates y)"
  shows "priestConsecrates oil"
  using assms by blast

lemma the_mechanical_arts_analogy_would_exclude_superior_preparation_for_a_lower_minister_if_it_applied_unchanged:
  fixes bishop priest :: "'e"
    and above preparesFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "above bishop priest"
      "(\<forall> x y. above x y \<longrightarrow> \<not> preparesFor x y)"
  shows "\<not> preparesFor bishop priest"
  using assms by blast

lemma episcopal_blessing_of_this_oil_follows_by_assimilating_it_to_other_sacramental_anointings:
  fixes anointing :: "'e"
    and anointingClass bishopBlessesMatter :: "'e \<Rightarrow> bool"
  assumes "anointingClass anointing"
      "(\<forall> x. anointingClass x \<longrightarrow> bishopBlessesMatter x)"
  shows "bishopBlessesMatter anointing"
  using assms by blast

lemma distinct_objects_of_consecration_allow_priestly_eucharistic_consecration_and_episcopal_preparation_to_coexist:
  fixes eucharisticElements altar priest :: "'e"
    and consecratedByPriest priorEpiscopalConsecration :: "'e \<Rightarrow> bool"
  assumes "consecratedByPriest eucharisticElements \<and> \<not> priorEpiscopalConsecration eucharisticElements"
      "priorEpiscopalConsecration altar \<and> priorEpiscopalConsecration priest"
  shows "((\<exists> x. consecratedByPriest x \<and> \<not> priorEpiscopalConsecration x)) \<and> ((\<exists> x. priorEpiscopalConsecration x))"
  using assms by blast

lemma a_material_that_acts_instrumentally_falls_under_the_order_of_efficient_causes_in_respect_of_its_power:
  fixes oil :: "'e"
    and instrumentOfDivineAction receivesFromHigher purelyPassive :: "'e \<Rightarrow> bool"
  assumes "instrumentOfDivineAction oil"
      "(\<forall> x. instrumentOfDivineAction x \<longrightarrow> receivesFromHigher x)"
      "(\<forall> x. instrumentOfDivineAction x \<longrightarrow> \<not> purelyPassive x)"
  shows "receivesFromHigher oil \<and> \<not> purelyPassive oil"
  using assms by blast

end
