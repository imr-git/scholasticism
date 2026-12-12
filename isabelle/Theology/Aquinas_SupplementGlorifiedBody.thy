theory Aquinas_SupplementGlorifiedBody
  imports Aquinas_SupplementResurrection
begin

lemma restoration_of_integrity_extends_to_the_parts_needed_for_operations:
  fixes organ :: "'e"
    and neededForOperation belongsToIntegrity restored :: "'e \<Rightarrow> bool"
  assumes "neededForOperation organ"
      "(\<forall> x. neededForOperation x \<longrightarrow> belongsToIntegrity x)"
      "(\<forall> x. belongsToIntegrity x \<longrightarrow> restored x)"
  shows "restored organ"
  using assms by blast

lemma a_secondary_perfection_can_contribute_to_the_restored_whole:
  fixes hair :: "'e"
    and contributesProtection secondaryPerfection restored :: "'e \<Rightarrow> bool"
  assumes "contributesProtection hair"
      "(\<forall> x. contributesProtection x \<longrightarrow> secondaryPerfection x)"
      "(\<forall> x. secondaryPerfection x \<longrightarrow> restored x)"
  shows "restored hair"
  using assms by blast

lemma incorporation_into_a_member_distinguishes_one_class_of_bodily_fluid:
  fixes tissue waste :: "'e"
    and incorporated discarded countsTowardIntegrity :: "'e \<Rightarrow> bool"
  assumes "incorporated tissue"
      "discarded waste"
      "(\<forall> x. incorporated x \<longrightarrow> countsTowardIntegrity x)"
      "(\<forall> x. discarded x \<longrightarrow> \<not> countsTowardIntegrity x)"
  shows "countsTowardIntegrity tissue \<and> \<not> countsTowardIntegrity waste"
  using assms by blast

lemma participation_in_human_form_and_material_origin_are_distinct_considerations:
  fixes newlyAssimilated :: "'e"
    and participatesInForm truePart fromFood :: "'e \<Rightarrow> bool"
  assumes "participatesInForm newlyAssimilated"
      "fromFood newlyAssimilated"
      "(\<forall> x. participatesInForm x \<longrightarrow> truePart x)"
  shows "truePart newlyAssimilated \<and> fromFood newlyAssimilated"
  using assms by blast

lemma the_sum_of_all_material_ever_assimilated_can_exceed_a_suitable_body:
  fixes historicalTotal matureMeasure :: "nat"
  assumes "matureMeasure < historicalTotal"
  shows "historicalTotal \<noteq> matureMeasure"
  using assms by auto

lemma the_source_places_restored_maturity_at_the_terminus_of_growth:
  fixes childhood maturity senescence :: "'e"
    and completeGrowth freeOfDecline :: "'e \<Rightarrow> bool"
  assumes "\<not> completeGrowth childhood"
      "completeGrowth maturity \<and> freeOfDecline maturity"
      "\<not> freeOfDecline senescence"
  shows "(completeGrowth maturity \<and> freeOfDecline maturity) \<and> \<not> (completeGrowth childhood \<and> freeOfDecline childhood) \<and> \<not> (completeGrowth senescence \<and> freeOfDecline senescence)"
  using assms by blast

lemma individual_measures_can_differ_under_one_rule_of_restoration:
  fixes first second :: "'e"
    and matureHeight restoredHeight :: "'e \<Rightarrow> nat"
  assumes "matureHeight first \<noteq> matureHeight second"
      "(\<forall> x. restoredHeight x = matureHeight x)"
  shows "restoredHeight first \<noteq> restoredHeight second"
  using assms by metis

lemma restoring_individual_sex_differences_does_not_entail_disordered_desire:
  fixes first second :: "'e"
    and sexOf :: "'e \<Rightarrow> 'f"
    and shameFromDesire :: "'e \<Rightarrow> bool"
  assumes "sexOf first \<noteq> sexOf second"
      "(\<forall> x. \<not> shameFromDesire x)"
  shows "sexOf first \<noteq> sexOf second \<and> \<not> shameFromDesire first \<and> \<not> shameFromDesire second"
  using assms by blast

lemma removing_a_maintenance_end_removes_the_need_for_its_operations:
  fixes nutrition :: "'e"
    and neededForGlorifiedLife presupposesLoss actualLoss :: "'e \<Rightarrow> bool"
  assumes "presupposesLoss nutrition"
      "(\<forall> x. neededForGlorifiedLife x \<longrightarrow> presupposesLoss x \<longrightarrow> actualLoss x)"
      "\<not> actualLoss nutrition"
  shows "\<not> neededForGlorifiedLife nutrition"
  using assms by blast

lemma complete_subordination_to_the_soul_excludes_harmful_change:
  fixes body :: "'e"
    and governedByGlorifiedSoul changeAgainstDisposition harmfulPassion :: "'e \<Rightarrow> bool"
  assumes "governedByGlorifiedSoul body"
      "(\<forall> x. governedByGlorifiedSoul x \<longrightarrow> \<not> changeAgainstDisposition x)"
      "(\<forall> x. harmfulPassion x \<longrightarrow> changeAgainstDisposition x)"
  shows "\<not> harmfulPassion body"
  using assms by blast

lemma degrees_in_a_cause_need_not_be_degrees_in_the_absence_of_suffering:
  fixes first second :: "'e"
    and dominion :: "'e \<Rightarrow> nat"
    and impassible :: "'e \<Rightarrow> bool"
  assumes "dominion first < dominion second"
      "(\<forall> x. impassible x)"
  shows "dominion first < dominion second \<and> impassible first \<and> impassible second"
  using assms by blast

lemma intentional_reception_in_sense_can_occur_without_material_alteration:
  fixes perception :: "'e"
    and sensibleFormReceived materialChange actualSense :: "'e \<Rightarrow> bool"
  assumes "sensibleFormReceived perception"
      "\<not> materialChange perception"
      "(\<forall> x. sensibleFormReceived x \<longrightarrow> actualSense x)"
  shows "actualSense perception \<and> \<not> materialChange perception"
  using assms by blast

lemma a_sense_power_can_be_present_without_its_accustomed_food_object:
  fixes taste :: "'e"
    and sensePower actsOnFood ingestsFood :: "'e \<Rightarrow> bool"
  assumes "sensePower taste"
      "(\<forall> x. actsOnFood x \<longrightarrow> ingestsFood x)"
      "\<not> ingestsFood taste"
  shows "sensePower taste \<and> \<not> actsOnFood taste"
  using assms by blast

lemma spiritual_governance_need_not_convert_a_body_into_a_spirit:
  fixes body :: "'e"
    and obedientToSpirit subtle remainsBody :: "'e \<Rightarrow> bool"
  assumes "obedientToSpirit body"
      "(\<forall> x. obedientToSpirit x \<longrightarrow> subtle x)"
      "remainsBody body"
  shows "subtle body \<and> remainsBody body"
  using assms by blast

lemma a_miraculous_colocation_need_not_be_a_property_of_glorification:
  fixes body :: "'e"
    and divinelyEnabled naturalToSubtlety colocated :: "'e \<Rightarrow> bool"
  assumes "divinelyEnabled body"
      "(\<forall> x. divinelyEnabled x \<longrightarrow> colocated x)"
      "\<not> naturalToSubtlety body"
  shows "colocated body \<and> \<not> naturalToSubtlety body"
  using assms by blast

lemma distinct_subsistence_can_be_preserved_with_shared_location:
  fixes first second :: "'e"
    and placeOf :: "'e \<Rightarrow> 'f"
  assumes "first \<noteq> second"
      "placeOf first = placeOf second"
  shows "\<not> ((\<forall> x y. placeOf x = placeOf y \<longrightarrow> x = y))"
  using assms by blast

lemma a_possible_effect_need_not_be_realized_between_two_glorified_bodies:
  fixes twoBlessed :: "'e"
    and possibleTogether sharesPlace orderedDistinct :: "'e \<Rightarrow> bool"
  assumes "possibleTogether twoBlessed"
      "orderedDistinct twoBlessed"
      "(\<forall> x. orderedDistinct x \<longrightarrow> \<not> sharesPlace x)"
  shows "possibleTogether twoBlessed \<and> \<not> sharesPlace twoBlessed"
  using assms by blast

lemma an_equal_dimensional_measure_excludes_a_smaller_occupied_place:
  fixes bodySize placeSize :: "nat"
  assumes "placeSize = bodySize"
  shows "\<not> placeSize < bodySize"
  using assms by simp

lemma tangibility_does_not_entail_palpable_resistance:
  fixes air :: "'e"
    and affectsTouch resists palpable :: "'e \<Rightarrow> bool"
  assumes "affectsTouch air"
      "\<not> resists air"
      "(\<forall> x. palpable x \<longrightarrow> resists x)"
  shows "affectsTouch air \<and> \<not> palpable air"
  using assms by blast

lemma mobility_under_the_will_is_a_further_effect_of_subordination:
  fixes body :: "'e"
    and fullyObedient respondsToWill agile :: "'e \<Rightarrow> bool"
  assumes "fullyObedient body"
      "(\<forall> x. fullyObedient x \<longrightarrow> respondsToWill x)"
      "(\<forall> x. respondsToWill x \<longrightarrow> agile x)"
  shows "agile body"
  using assms by blast

lemma a_change_of_location_need_not_interrupt_the_vision_of_god:
  fixes saint :: "'e"
    and fromPlace toPlace :: "'f"
    and enjoysVisionAt :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "fromPlace \<noteq> toPlace"
      "(\<forall> place. enjoysVisionAt saint place)"
  shows "fromPlace \<noteq> toPlace \<and> enjoysVisionAt saint fromPlace \<and> enjoysVisionAt saint toPlace"
  using assms by blast

lemma very_rapid_motion_does_not_identify_its_two_temporal_bounds:
  fixes beginning ending :: "'e"
    and precedes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "precedes beginning ending"
      "(\<forall> t. \<not> precedes t t)"
  shows "beginning \<noteq> ending"
  using assms by metis

lemma bodily_brightness_functions_as_a_sign_of_the_souls_glory:
  fixes soul body :: "'e"
    and glorifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and luminous disclosesGlory :: "'e \<Rightarrow> bool"
  assumes "glorifies soul body"
      "(\<forall> x y. glorifies x y \<longrightarrow> luminous y)"
      "(\<forall> y. luminous y \<longrightarrow> disclosesGlory y)"
  shows "disclosesGlory body"
  using assms by blast

lemma ordinary_sight_can_receive_a_luminosity_of_the_same_sensible_kind:
  fixes brightness :: "'e"
    and visibleKind exceedsNaturalVision visibleToOrdinarySight :: "'e \<Rightarrow> bool"
  assumes "visibleKind brightness"
      "\<not> exceedsNaturalVision brightness"
      "(\<forall> x. visibleKind x \<longrightarrow> \<not> exceedsNaturalVision x \<longrightarrow> visibleToOrdinarySight x)"
  shows "visibleToOrdinarySight brightness"
  using assms by blast

lemma the_power_to_withhold_an_effect_differs_from_invisibility_by_nature:
  fixes body :: "'e"
    and capableOfVisibility manifestsToEye visibleHere :: "'e \<Rightarrow> bool"
  assumes "capableOfVisibility body"
      "\<not> manifestsToEye body"
      "(\<forall> x. visibleHere x \<longrightarrow> manifestsToEye x)"
  shows "capableOfVisibility body \<and> \<not> visibleHere body"
  using assms by blast

lemma restoration_of_integrity_need_not_confer_the_gifts_of_glory:
  fixes body :: "'e"
    and integral glorified passible :: "'e \<Rightarrow> bool"
  assumes "integral body"
      "\<not> glorified body"
      "(\<forall> x. integral x \<longrightarrow> \<not> glorified x \<longrightarrow> passible x)"
  shows "integral body \<and> passible body"
  using assms by blast

lemma incorruptibility_can_result_from_the_absence_of_a_moving_cause:
  fixes body :: "'e"
    and activeCause corrupts retainsNaturalSusceptibility :: "'e \<Rightarrow> bool"
  assumes "\<not> activeCause body"
      "(\<forall> x. corrupts x \<longrightarrow> activeCause x)"
      "retainsNaturalSusceptibility body"
  shows "\<not> corrupts body \<and> retainsNaturalSusceptibility body"
  using assms by blast

lemma suffering_is_distinct_from_being_destroyed:
  fixes body :: "'e"
    and suffers destroyed :: "'e \<Rightarrow> bool"
  assumes "suffers body"
      "\<not> destroyed body"
  shows "\<not> ((\<forall> x. suffers x \<longrightarrow> destroyed x))"
  using assms by blast

end
