theory Aquinas_TheUpperWatersTheirInterpretationAndTheLimitsOfPhysicalAnalogy
  imports Aquinas_TheFirmamentAndTheEvidenceForChoosingAReadingOfGenesis Lombard_Firmament_And_Sabbath_Arguments
begin

lemma the_heaviness_of_water_excludes_its_natural_rest_above_only_given_a_single_lower_place_for_every_instance:
  fixes upper :: "'kind"
    and water heavy restsAbove :: "'kind \<Rightarrow> bool"
  assumes "water upper"
    "\<forall> x. water x \<longrightarrow> heavy x"
    "\<forall> x. heavy x \<longrightarrow> \<not> restsAbove x"
  shows "heavy upper \<and> \<not> restsAbove upper"
  using assms by blast

lemma the_experiment_with_flowing_water_on_a_rounded_exterior_needs_both_fluidity_and_that_exterior_shape:
  fixes fluid roundedOutside sustained :: "bool"
  assumes "fluid"
    "roundedOutside"
    "fluid \<longrightarrow> roundedOutside \<longrightarrow> \<not> sustained"
  shows "\<not> sustained \<and> (sustained \<longrightarrow> \<not> (fluid \<and> roundedOutside))"
  using assms by blast

lemma exclusion_of_mixing_above_the_sky_excludes_useful_waters_there_only_if_mixture_is_their_only_possible_use:
  fixes upper :: "'kind"
    and localMixture useful instituted :: "'kind \<Rightarrow> bool"
  assumes "\<not> localMixture upper"
    "\<forall> x. useful x \<longrightarrow> localMixture x"
    "\<forall> x. instituted x \<longrightarrow> useful x"
  shows "\<not> useful upper \<and> \<not> instituted upper"
  using assms by blast

lemma the_genesis_division_gives_waters_on_both_sides_of_the_named_boundary_before_choosing_the_kind_of_heaven:
  fixes low air stars upper :: "nat"
  assumes "low < air \<and> air < stars \<and> stars < upper"
  shows "(low < air \<and> air < upper) \<and> (low < stars \<and> stars < upper) \<and> \<not> (\<forall> x. low < x \<longrightarrow> x < upper \<longrightarrow> x = stars)"
  proof -
  show ?thesis by (rule the_division_of_the_waters_requires_a_middle_boundary_but_its_identification_with_the_starry_heaven_adds_a_premise[OF assms])
qed

lemma the_common_scriptural_assertion_of_waters_above_survives_the_alternative_identifications_of_the_firmament:
  fixes firmament upper :: "'kind"
    and waters :: "'person"
    and above :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and airy starry :: "'kind \<Rightarrow> bool"
  assumes "above waters firmament"
    "airy firmament \<or> starry firmament"
    "above waters upper \<and> airy upper \<and> \<not> starry upper"
  shows "((airy firmament \<and> above waters firmament) \<or> (starry firmament \<and> above waters firmament)) \<and> \<not> (\<forall> f. above waters f \<longrightarrow> starry f)"
  proof -
  note h = the_waters_above_and_the_identity_of_the_firmament[where firmament=firmament and upperWaters=waters and above=above and airy=airy and starry=starry, OF assms(1,2)]
  show ?thesis using h assms(3) by blast
qed

lemma the_psalmists_invitation_to_fire_and_hail_shows_why_the_invitation_to_the_waters_does_not_imply_that_they_are_intelligent:
  fixes water fire observer :: "'kind"
    and addressed rational considers praises :: "'kind \<Rightarrow> bool"
  assumes "addressed water \<and> addressed fire"
    "\<not> rational fire"
    "rational observer \<and> considers observer"
    "\<forall> p. rational p \<longrightarrow> considers p \<longrightarrow> praises p"
  shows "(addressed water \<and> praises observer) \<and> \<not> (\<forall> x. addressed x \<longrightarrow> rational x)"
  using assms by blast

lemma the_scholastic_possibilities_of_solid_water_and_fine_drops_remain_distinct_from_aquinass_decision_about_superstellar_vapor:
  fixes solidModel dropModel :: "'kind"
    and water solid drops :: "'kind \<Rightarrow> bool"
  assumes "solid solidModel"
    "drops dropModel"
    "\<forall> r. solid r \<longrightarrow> water r"
    "\<forall> r. drops r \<longrightarrow> water r"
    "\<not> solid dropModel \<and> \<not> drops solidModel"
  shows "(water solidModel \<and> water dropModel) \<and> (\<not> (\<forall> r. water r \<longrightarrow> solid r) \<and> \<not> (\<forall> r. water r \<longrightarrow> drops r)) \<and> solidModel \<noteq> dropModel"
  proof -
  note h = affirming_upper_waters_leaves_their_mode_of_suspension_open[where bedan=solidModel and augustinian=dropModel and water=water and solid=solid and drops=drops, OF assms]
  show ?thesis using h assms(1,5) by blast
qed

lemma water_as_a_name_for_transparency_and_water_as_a_name_for_bodily_matter_have_different_ranges_from_elemental_water:
  fixes sphere stuff :: "'kind"
    and transparent material waterElement calledWater :: "'kind \<Rightarrow> bool"
  assumes "transparent sphere \<and> \<not> waterElement sphere"
    "material stuff"
    "\<forall> x. transparent x \<longrightarrow> calledWater x"
    "\<forall> x. material x \<longrightarrow> calledWater x"
  shows "(calledWater sphere \<and> \<not> waterElement sphere) \<and> calledWater stuff \<and> \<not> (\<forall> x. calledWater x \<longrightarrow> waterElement x)"
  using assms by blast

lemma the_perceived_behavior_of_atmospheric_water_does_not_establish_its_ascent_through_the_starry_sky:
  fixes cloud :: "'kind"
    and ceiling summit stars :: "nat"
    and level :: "'kind \<Rightarrow> nat"
    and vapor :: "'kind \<Rightarrow> bool"
  assumes "vapor cloud \<and> level cloud < summit"
    "ceiling < stars"
    "\<forall> v. vapor v \<longrightarrow> level v \<le> ceiling"
  shows "(vapor cloud \<and> level cloud < summit) \<and> (\<forall> v. vapor v \<longrightarrow> level v < stars) \<and> \<not> (\<exists> v. vapor v \<and> stars \<le> level v)"
  proof -
  have h: "\<forall>v. vapor v \<longrightarrow> level v < stars" using assms(2,3) by (meson le_less_trans)
  show ?thesis using h assms(1) by (meson not_le)
qed

lemma unbounded_geometrical_subdivision_does_not_imply_unbounded_rarefaction_of_a_particular_natural_body:
  fixes limit :: "nat"
    and possibleDegree :: "nat \<Rightarrow> bool"
  assumes "\<forall> d. possibleDegree d \<longrightarrow> d \<le> limit"
  shows "(\<forall> n::nat. \<exists> m. n < m) \<and> \<not> possibleDegree (limit + 1)"
  proof -
  have growth: "\<forall>n::nat. \<exists>m. n < m" by (meson lessI)
  show ?thesis using growth assms by auto
qed

lemma the_power_to_suspend_heavy_water_by_miracle_does_not_identify_its_natural_mode_of_support:
  fixes exceptional ordinary :: "'kind"
    and possibleByPower naturalSupport waterPresent :: "'kind \<Rightarrow> bool"
  assumes "possibleByPower exceptional \<and> waterPresent exceptional \<and> \<not> naturalSupport exceptional"
    "naturalSupport ordinary \<and> waterPresent ordinary"
  shows "(waterPresent ordinary \<and> naturalSupport ordinary) \<and> (waterPresent exceptional \<and> \<not> naturalSupport exceptional) \<and> \<not> (\<forall> r. possibleByPower r \<longrightarrow> naturalSupport r)"
  using assms by blast

lemma a_concave_interior_does_not_determine_the_upper_surfaces_shape_and_solid_water_does_not_meet_the_assumption_of_fluidity:
  fixes bath ice :: "'kind"
    and concaveInside roundedOutside solid flows :: "'kind \<Rightarrow> bool"
  assumes "concaveInside bath \<and> \<not> roundedOutside bath"
    "solid ice"
    "\<forall> x. solid x \<longrightarrow> \<not> flows x"
  shows "(\<not> (\<forall> x. concaveInside x \<longrightarrow> roundedOutside x)) \<and> \<not> flows ice"
  using assms by blast

lemma rain_continued_generation_and_cooling_belong_to_three_different_proposed_functions_of_the_upper_waters:
  fixes rain rotation cooling :: "'kind"
    and rains generates tempers useful mixes :: "'kind \<Rightarrow> bool"
  assumes "rains rain \<and> generates rotation \<and> tempers cooling"
    "\<forall> x. rains x \<or> generates x \<or> tempers x \<longrightarrow> useful x"
    "\<not> mixes rotation"
  shows "(useful rain \<and> useful rotation \<and> useful cooling) \<and> \<not> (\<forall> x. useful x \<longrightarrow> mixes x)"
  using assms by blast

lemma saturns_attributed_coldness_cannot_by_itself_establish_the_proposed_cooling_water_above_the_sky:
  fixes cooled other :: "'kind"
    and saturnCalledCold upperWaterCools :: "'kind \<Rightarrow> bool"
  assumes "upperWaterCools cooled"
    "\<forall> x. upperWaterCools x \<longrightarrow> saturnCalledCold x"
    "saturnCalledCold other \<and> \<not> upperWaterCools other"
  shows "(saturnCalledCold cooled \<and> saturnCalledCold other) \<and> \<not> (\<forall> x. saturnCalledCold x \<longrightarrow> upperWaterCools x)"
  using assms by blast

end
