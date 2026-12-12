theory Aquinas_TheGatheringOfWatersTheAppearanceOfLandAndTheOrderOfFormation
  imports Aquinas_CountingTheHeavensAsAWholeAsRegionsAndAsKindsOfVision
begin

lemma using_the_imperative_of_making_in_two_narrated_works_does_not_extend_it_to_the_third_without_a_uniformity_premise:
  fixes light firmament gathering :: "'kind"
    and inSeries usesMaking :: "'kind \<Rightarrow> bool"
  assumes "usesMaking light \<and> usesMaking firmament"
    "inSeries gathering"
    "\<forall> x. inSeries x \<longrightarrow> usesMaking x"
  shows "(usesMaking light \<and> usesMaking firmament \<and> usesMaking gathering) \<and> (\<not> usesMaking gathering \<longrightarrow> \<not> (\<forall> x. inSeries x \<longrightarrow> usesMaking x))"
  using assms by blast

lemma a_world_completely_covered_by_water_has_no_previously_dry_receptacle_for_the_gathering_if_such_a_space_is_required:
  fixes onEarth covered readyAsDryReceptacle :: "'kind \<Rightarrow> bool"
  assumes "\<forall> r. onEarth r \<longrightarrow> covered r"
    "\<forall> r. readyAsDryReceptacle r \<longrightarrow> onEarth r \<and> \<not> covered r"
  shows "\<not> (\<exists> r. readyAsDryReceptacle r)"
  using assms by blast

lemma two_bodies_of_water_without_continuity_defeat_the_single_place_claim_only_if_that_claim_requires_direct_continuity:
  fixes lake spring :: "'kind"
    and continuous :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and onePlace :: "bool"
  assumes "\<not> continuous lake spring"
    "onePlace \<longrightarrow> (\<forall> x y. continuous x y)"
  shows "\<not> onePlace \<and> \<not> (\<forall> x y. continuous x y)"
  using assms by blast

lemma the_ordinary_flow_of_water_would_remove_the_need_for_a_command_only_if_natural_motion_excludes_divine_institution:
  fixes flow :: "'kind"
    and natural orderedByCommand :: "'kind \<Rightarrow> bool"
  assumes "natural flow"
    "\<forall> x. natural x \<longrightarrow> \<not> orderedByCommand x"
  shows "\<not> orderedByCommand flow \<and> (orderedByCommand flow \<longrightarrow> \<not> (\<forall> x. natural x \<longrightarrow> \<not> orderedByCommand x))"
  using assms by blast

lemma an_earlier_mention_of_earth_excludes_a_first_occurrence_of_the_word_on_day_three_without_excluding_a_later_naming_in_another_sense:
  fixes firstUse namingDay :: "nat"
  assumes "firstUse < 3"
    "namingDay = 3"
  shows "firstUse < namingDay \<and> firstUse \<noteq> namingDay"
  using assms by auto

lemma the_third_day_formula_associates_the_gathering_and_dry_appearance_with_the_same_narrated_work:
  fixes gathering appearance :: "'kind"
    and dayOf :: "'kind \<Rightarrow> nat"
    and sameWork :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sameWork gathering appearance"
    "dayOf appearance = 3"
    "\<forall> x y. sameWork x y \<longrightarrow> dayOf x = dayOf y"
  shows "dayOf gathering = 3 \<and> dayOf gathering = dayOf appearance"
  using assms by simp

lemma three_ranks_of_formation_can_have_one_temporal_origin_on_the_augustinian_reading_of_the_days:
  fixes spiritual celestial elemental :: "'kind"
    and rank began :: "'kind \<Rightarrow> nat"
  assumes "rank spiritual < rank celestial \<and> rank celestial < rank elemental"
    "began spiritual = began celestial \<and> began celestial = began elemental"
  shows "(rank spiritual < rank elemental \<and> began spiritual = began elemental) \<and> \<not> (\<forall> x y. rank x < rank y \<longrightarrow> began x < began y)"
  using assms by (metis less_irrefl less_trans)

lemma the_three_reported_bodily_deficiencies_have_different_resolutions_under_the_temporal_reading:
  fixes sky water land :: "'kind"
    and resolvesDarkness ordersWaters exposesLand :: "'kind \<Rightarrow> bool"
  assumes "resolvesDarkness sky \<and> \<not> exposesLand sky"
    "ordersWaters water \<and> \<not> resolvesDarkness water"
    "exposesLand land \<and> \<not> ordersWaters land"
  shows "sky \<noteq> water \<and> water \<noteq> land \<and> sky \<noteq> land"
  using assms by blast

lemma removing_the_water_cover_makes_the_land_visible_without_a_new_production_of_its_earthly_substance:
  fixes land :: "'kind"
    and covered exposed visible formerly nowCovered existed :: "'kind \<Rightarrow> bool"
  assumes "formerly land"
    "\<forall> x. formerly x \<longrightarrow> covered x"
    "\<forall> x. formerly x \<longrightarrow> \<not> nowCovered x"
    "\<forall> x. covered x \<longrightarrow> \<not> nowCovered x \<longrightarrow> exposed x"
    "\<forall> x. exposed x \<longrightarrow> visible x"
    "existed land"
  shows "(visible land \<and> existed land) \<and> \<not> nowCovered land"
  proof -
  note h = uncovering_dry_land_supplies_the_missing_distinction[where earth=land and covered=covered and exposed=exposed and visible=visible and formerly=formerly and nowCovered=nowCovered, OF assms(1,2,3,4,5)]
  show ?thesis using h assms(1,3,6) by blast
qed

lemma the_substantial_forms_supply_the_characteristic_mobility_of_water_and_the_appearance_of_dry_earth_without_a_prior_duration_of_unformed_matter:
  fixes matter water earth :: "'kind"
    and date :: "'kind \<Rightarrow> nat"
    and flows exposed :: "'kind \<Rightarrow> bool"
  assumes "date matter = date water \<and> date matter = date earth"
    "flows water"
    "exposed earth \<and> \<not> flows earth"
  shows "(date water = date earth \<and> water \<noteq> earth) \<and> (flows water \<and> exposed earth) \<and> \<not> (date matter < date water)"
  using assms by auto

lemma a_change_only_of_location_does_not_require_making_a_new_substance_under_the_bodily_reading:
  fixes before after :: "'kind"
    and subject place :: "'kind \<Rightarrow> 'person"
  assumes "subject before = subject after"
    "place before \<noteq> place after"
  shows "(subject before = subject after \<and> before \<noteq> after) \<and> \<not> (\<forall> x y. subject x = subject y \<longrightarrow> place x = place y)"
  using assms by blast

lemma enlarging_a_basin_or_reducing_occupied_volume_gives_two_different_ways_to_gather_preexisting_water:
  fixes initialSpace originalVolume newSpace compactVolume :: "nat"
  assumes "initialSpace < originalVolume"
    "originalVolume \<le> newSpace"
    "compactVolume \<le> initialSpace"
  shows "((originalVolume \<le> newSpace \<and> initialSpace < newSpace) \<and> (compactVolume \<le> initialSpace \<and> compactVolume < originalVolume)) \<and> \<not> (originalVolume \<le> initialSpace)"
  proof -
  note h = either_added_capacity_or_a_smaller_occupied_volume_can_allow_the_gathered_waters_to_fit[where initialSpace=initialSpace and originalVolume=originalVolume and newSpace=newSpace and compactVolume=compactVolume, OF assms]
  show ?thesis using h assms(1) by auto
qed

lemma a_shore_lower_than_a_neighboring_sea_does_not_alone_prove_a_steeper_water_surface_out_in_that_sea:
  fixes coast inland seaHere seaThere :: "nat"
  assumes "inland < seaHere"
    "seaHere = seaThere"
    "coast = seaHere"
  shows "(inland < seaThere \<and> coast = seaThere) \<and> \<not> (seaHere < seaThere \<or> seaThere < seaHere)"
  using assms by auto

lemma creation_in_an_already_gathered_state_does_not_require_a_prior_time_when_water_covered_all_the_land:
  fixes initial :: "'kind"
    and time :: "'kind \<Rightarrow> nat"
    and gathered covered :: "'kind \<Rightarrow> bool"
  assumes "\<forall> s. time initial \<le> time s"
    "gathered initial"
    "\<not> covered initial"
  shows "(gathered initial \<and> \<not> covered initial) \<and> \<not> (\<exists> s. time s < time initial \<and> covered s)"
  using assms by (meson not_le)

lemma sharing_a_terminus_in_the_sea_can_connect_distinct_bodies_of_water_through_intermediate_courses:
  fixes sea first second :: "'kind"
    and joins :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. joins x sea"
    "\<forall> x y. joins x y \<longrightarrow> joins y x"
    "\<forall> x y z. joins x y \<longrightarrow> joins y z \<longrightarrow> joins x z"
    "first \<noteq> second"
  shows "(\<forall> x y. joins x y) \<and> (\<exists> x y. joins x y \<and> x \<noteq> y)"
  proof -
  note h = waters_joined_to_one_sea_form_one_connected_gathering[where ocean=sea and joins=joins, OF assms(1,2,3)]
  show ?thesis using h assms(4) by blast
qed

lemma the_need_for_land_habitable_by_terrestrial_life_adds_an_end_to_the_account_of_waters_natural_motion:
  fixes land :: "'kind"
    and supportsLife exposed solarProcess boundedByCommand :: "'kind \<Rightarrow> bool"
  assumes "supportsLife land"
    "\<forall> r. supportsLife r \<longrightarrow> exposed r"
    "solarProcess land"
    "boundedByCommand land"
  shows "(exposed land \<and> boundedByCommand land) \<and> \<not> (\<forall> r. solarProcess r \<longrightarrow> \<not> boundedByCommand r)"
  using assms by blast

lemma fulfilling_the_command_through_a_natural_power_received_at_institution_preserves_the_waters_own_motion:
  fixes water :: "'kind"
    and commanded hasInclination flows fulfils :: "'kind \<Rightarrow> bool"
  assumes "commanded water"
    "\<forall> x. commanded x \<longrightarrow> hasInclination x"
    "\<forall> x. hasInclination x \<longrightarrow> flows x"
    "\<forall> x. commanded x \<longrightarrow> flows x \<longrightarrow> fulfils x"
  shows "(hasInclination water \<and> flows water \<and> fulfils water) \<and> \<not> (\<forall> x. flows x \<longrightarrow> \<not> fulfils x)"
  using assms by blast

lemma common_earth_can_include_the_covered_floor_while_earth_as_dry_land_excludes_it:
  fixes shore floor :: "'kind"
    and earth dry namedAgainstSea :: "'kind \<Rightarrow> bool"
  assumes "earth shore \<and> dry shore"
    "earth floor \<and> \<not> dry floor"
    "\<forall> x. namedAgainstSea x \<longleftrightarrow> earth x \<and> dry x"
  shows "(namedAgainstSea shore \<and> earth floor \<and> \<not> namedAgainstSea floor) \<and> \<not> (\<forall> x. earth x \<longrightarrow> namedAgainstSea x)"
  using assms by blast

end
