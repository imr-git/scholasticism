theory Aquinas_BoundariesBetweenWatersAndTheScopeOfVisibleNames
  imports Aquinas_TheUpperWatersTheirInterpretationAndTheLimitsOfPhysicalAnalogy
begin

lemma one_natural_resting_place_for_each_species_would_give_the_two_waters_the_same_resting_place_if_their_species_are_the_same:
  fixes upper lower :: "'person"
    and species naturalPlace :: "'person \<Rightarrow> 'kind"
  assumes "species upper = species lower"
    "\<forall> x y. species x = species y \<longrightarrow> naturalPlace x = naturalPlace y"
  shows "naturalPlace upper = naturalPlace lower \<and> (naturalPlace upper \<noteq> naturalPlace lower \<longrightarrow> species upper \<noteq> species lower)"
  using assms by blast

lemma different_species_would_need_no_external_agent_to_give_their_difference_if_the_difference_already_belongs_to_their_forms:
  fixes upper lower :: "'kind"
    and naturalKind :: "'kind \<Rightarrow> 'kind"
    and givesSpecificDifference :: "bool"
  assumes "naturalKind upper \<noteq> naturalKind lower"
    "givesSpecificDifference \<longrightarrow> naturalKind upper = naturalKind lower"
  shows "\<not> givesSpecificDifference \<and> upper \<noteq> lower"
  using assms by blast

lemma the_comparison_with_a_wall_in_a_river_requires_contact_on_both_sides_of_the_supposed_partition:
  fixes riverWall sky :: "'kind"
    and upperContact lowerContact actsAsWall :: "'kind \<Rightarrow> bool"
  assumes "upperContact riverWall \<and> lowerContact riverWall"
    "\<not> lowerContact sky"
    "\<forall> x. actsAsWall x \<longrightarrow> upperContact x \<and> lowerContact x"
  shows "(upperContact riverWall \<and> lowerContact riverWall) \<and> \<not> actsAsWall sky \<and> riverWall \<noteq> sky"
  using assms by blast

lemma the_command_placing_a_firmament_in_the_middle_implies_distinct_upper_and_lower_waters_under_incompatible_sides:
  fixes firmament :: "'kind"
    and upper lower :: "'person"
    and above below :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "above upper firmament"
    "below lower firmament"
    "\<forall> x y. above x y \<longrightarrow> \<not> below x y"
  shows "(above upper firmament \<and> below lower firmament) \<and> upper \<noteq> lower"
  proof -
  note h = a_division_between_two_regions_of_water[where sky=firmament and upper=upper and lower=lower and above=above and below=below, OF assms]
  show ?thesis using h assms(1,2) by blast
qed

lemma a_reading_that_entails_infinite_water_outside_the_sky_is_disqualified_if_that_cosmology_is_demonstrably_false:
  fixes genesis account :: "'kind"
    and proposed secured refuted admissible official impliesInfinite :: "'kind \<Rightarrow> bool"
  assumes "secured genesis"
    "\<forall> x. proposed x \<longrightarrow> admissible x \<longrightarrow> \<not> refuted x"
    "proposed account \<and> impliesInfinite account"
    "\<forall> x. impliesInfinite x \<longrightarrow> refuted x"
    "\<forall> x. official x \<longrightarrow> admissible x"
  shows "secured genesis \<and> \<not> admissible account \<and> \<not> official account"
  proof -
  have r: "proposed account \<and> refuted account" using assms(3,4) by blast
  note h = holding_the_scriptural_witness_true_excludes_pinning_its_meaning_to_a_physical_exposition_refuted_by_certain_evidence[where scripture=genesis and proposal=account and proposed=proposed and secured=secured and refuted=refuted and admissible=admissible and assigned=official, OF assms(1,2) r assms(5)]
  show ?thesis using h by blast
qed

lemma naming_earth_and_water_for_the_novice_leaves_an_unseen_bodily_medium_available_as_an_inference_from_light_and_darkness:
  fixes earth water air :: "'kind"
    and named bodily transparent manifestsLight :: "'kind \<Rightarrow> bool"
  assumes "named earth \<and> named water"
    "\<not> named air"
    "manifestsLight air"
    "\<forall> x. manifestsLight x \<longrightarrow> transparent x"
    "\<forall> x. transparent x \<longrightarrow> bodily x"
  shows "(named earth \<and> named water) \<and> (bodily air \<and> \<not> named air) \<and> \<not> (\<forall> x. bodily x \<longrightarrow> named x)"
  using assms by blast

lemma the_stellar_and_atmospheric_boundaries_can_both_divide_transparent_bodies_under_an_extended_use_of_waters:
  fixes low cloud stars upper :: "nat"
  assumes "low < cloud \<and> cloud < stars \<and> stars < upper"
  shows "((low < cloud \<and> cloud < upper) \<and> (low < stars \<and> stars < upper)) \<and> cloud \<noteq> stars \<and> \<not> (\<forall> h. low < h \<longrightarrow> h < upper \<longrightarrow> h = stars)"
  proof -
  note h = the_division_of_the_waters_requires_a_middle_boundary_but_its_identification_with_the_starry_heaven_adds_a_premise[where low=low and air=cloud and stars=stars and upper=upper, OF assms]
  show ?thesis using h assms by auto
qed

lemma the_place_where_rain_is_generated_can_differ_from_its_natural_place_of_rest_while_its_species_remains_the_same:
  fixes rain pool :: "'person"
    and sky ground :: "'kind"
    and species :: "'person \<Rightarrow> 'kind"
    and generated rests :: "'person \<Rightarrow> 'kind"
  assumes "species rain = species pool"
    "\<forall> x y. species x = species y \<longrightarrow> rests x = rests y"
    "generated rain = sky \<and> rests pool = ground"
    "sky \<noteq> ground"
  shows "(rests rain = ground \<and> generated rain \<noteq> rests rain) \<and> species rain = species pool"
  using assms by metis

lemma a_common_limit_between_two_kinds_need_not_be_what_makes_their_species_different:
  fixes upper lower :: "'kind"
    and species :: "'kind \<Rightarrow> 'kind"
    and boundedBySky :: "'kind \<Rightarrow> bool"
    and causesNewDifference :: "bool"
  assumes "boundedBySky upper \<and> boundedBySky lower"
    "species upper \<noteq> species lower"
    "causesNewDifference \<longrightarrow> species upper = species lower"
  shows "(boundedBySky upper \<and> boundedBySky lower) \<and> \<not> causesNewDifference"
  using assms by blast

lemma the_lower_boundary_can_touch_a_body_called_water_even_when_it_does_not_touch_elemental_water:
  fixes air upper :: "'kind"
    and transparent calledWater elemental touches :: "'kind \<Rightarrow> bool"
  assumes "touches air \<and> touches upper"
    "transparent air \<and> transparent upper"
    "\<forall> x. transparent x \<longrightarrow> calledWater x"
    "\<not> elemental air"
  shows "((touches air \<and> calledWater air) \<and> (touches upper \<and> calledWater upper)) \<and> \<not> (\<forall> x. touches x \<longrightarrow> calledWater x \<longrightarrow> elemental x)"
  using assms by blast

end
