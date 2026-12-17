theory Aquinas_TheDaysOfAdorningAndTheDelayedNamingOfTheLuminaries
  imports Aquinas_TheEmpyreanAlreadyPossessedAndTheHeightDesiredInIsaiah
begin

lemma a_luminary_whose_matter_cannot_bear_an_alien_substantial_form_cannot_first_receive_its_own_form_after_that_matter_was_already_present:
  fixes prior :: "'kind"
    and matter form :: "'kind \<Rightarrow> bool"
    and namedDay :: "'kind \<Rightarrow> nat"
  assumes "matter prior"
    "\<forall> t. matter t \<longrightarrow> form t"
    "namedDay prior < 4"
  shows "(form prior \<and> namedDay prior < 4) \<and> \<not> (\<forall> t. form t \<longrightarrow> 4 \<le> namedDay t)"
  using assms by (meson not_le)

lemma the_presence_of_first_day_light_implies_an_already_complete_luminary_only_on_the_objectors_vessel_assumption:
  fixes first :: "'kind"
    and light completeLuminary :: "'kind \<Rightarrow> bool"
  assumes "light first"
    "\<forall> t. light t \<longrightarrow> completeLuminary t"
  shows "completeLuminary first \<and> (\<not> completeLuminary first \<longrightarrow> \<not> (\<forall> t. light t \<longrightarrow> completeLuminary t))"
  using assms by blast

lemma the_analogy_with_rooted_plants_dates_the_stars_with_the_firmament_only_if_placement_always_entails_simultaneous_formation:
  fixes plant earth star sky :: "'kind"
    and fixedIn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and date :: "'kind \<Rightarrow> nat"
  assumes "fixedIn plant earth \<and> fixedIn star sky"
    "\<forall> x y. fixedIn x y \<longrightarrow> date x = date y"
  shows "(date plant = date earth \<and> date star = date sky) \<and> (date star \<noteq> date sky \<longrightarrow> \<not> (\<forall> x y. fixedIn x y \<longrightarrow> date x = date y))"
  using assms by blast

lemma the_priority_of_a_cause_would_exclude_fourth_day_sunlight_as_the_indispensable_origin_of_third_day_plants:
  fixes sunDate plantDate :: "nat"
    and indispensableOriginalCause :: "bool"
  assumes "sunDate = 4"
    "plantDate = 3"
    "indispensableOriginalCause \<longrightarrow> sunDate \<le> plantDate"
  shows "\<not> indispensableOriginalCause"
  using assms by auto

lemma a_star_larger_than_the_moon_would_displace_the_moon_only_if_greatness_in_genesis_is_a_ranking_by_intrinsic_size:
  fixes moon star :: "'kind"
    and size :: "'kind \<Rightarrow> nat"
    and greatestNamed :: "'kind \<Rightarrow> bool"
  assumes "size moon < size star"
    "\<forall> x. greatestNamed x \<longrightarrow> (\<forall> y. size y \<le> size x)"
  shows "\<not> greatestNamed moon \<and> \<not> (\<forall> y. size y \<le> size moon)"
  using assms by (meson not_le)

lemma genesis_places_the_sun_and_moon_in_the_same_fourth_day_unit:
  fixes sun moon :: "'kind"
    and day :: "'kind \<Rightarrow> nat"
    and dayRuler :: "'kind \<Rightarrow> bool"
  assumes "day sun = 4 \<and> day moon = 4"
    "dayRuler sun \<and> \<not> dayRuler moon"
  shows "(day sun = day moon \<and> sun \<noteq> moon) \<and> \<not> (\<forall> x y. day x = day y \<longrightarrow> (dayRuler x \<longleftrightarrow> dayRuler y))"
  using assms by metis

lemma a_work_can_be_complete_in_its_intrinsic_parts_before_receiving_a_distinct_mobile_adornment:
  fixes part garment :: "'kind"
    and perfects adorns intrinsic :: "'kind \<Rightarrow> bool"
  assumes "perfects part \<and> intrinsic part"
    "adorns garment \<and> \<not> intrinsic garment"
  shows "(perfects part \<and> adorns garment \<and> part \<noteq> garment) \<and> \<not> (\<forall> x. adorns x \<longrightarrow> intrinsic x)"
  using assms by blast

lemma the_fifth_day_can_adorn_both_water_and_air_between_the_fourth_day_lights_and_the_sixth_day_land_animals:
  fixes sky air water earth :: "'kind"
    and adorned :: "'kind \<Rightarrow> nat"
  assumes "adorned sky = 4"
    "adorned air = 5 \<and> adorned water = 5"
    "adorned earth = 6"
    "air \<noteq> water"
  shows "((adorned sky < adorned air \<and> adorned water < adorned earth) \<and> adorned air = adorned water) \<and> \<not> (\<forall> x y. adorned x = adorned y \<longrightarrow> x = y)"
  proof -
  note h = the_three_days_of_adornment_can_furnish_four_distinct_regions_because_air_and_water_receive_their_ornaments_on_one_day[where heaven=sky and air=air and water=water and earth=earth and adorned=adorned, OF assms]
  show ?thesis using h by blast
qed

lemma the_firmament_lacks_the_generative_power_attributed_to_earth_and_so_the_reading_of_plants_in_their_causes_does_not_delay_the_actual_lights:
  fixes sky lamp earth plant :: "'kind"
    and issued canProduce :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and actual :: "'kind \<Rightarrow> bool"
  assumes "actual lamp \<or> issued sky lamp"
    "\<forall> x y. issued x y \<longrightarrow> canProduce x y"
    "\<not> canProduce sky lamp"
    "canProduce earth plant"
  shows "(actual lamp \<and> \<not> issued sky lamp) \<and> canProduce earth plant"
  proof -
  note h = the_firmament_cannot_produce_its_luminaries[where heaven=sky and lamp=lamp and issuedFrom=issued and capableOf=canProduce and initialActual=actual, OF assms(1,2,3)]
  show ?thesis using h assms(2,3,4) by blast
qed

lemma a_fourth_day_endowment_does_not_imply_an_alien_substantial_form_in_the_suns_matter_at_creation:
  fixes sun :: "'kind"
    and alienForm laterSubstantial laterOffice :: "'kind \<Rightarrow> bool"
  assumes "\<not> alienForm sun"
    "\<forall> x. laterSubstantial x \<longrightarrow> alienForm x"
    "laterSubstantial sun \<or> laterOffice sun"
  shows "(laterOffice sun \<and> \<not> laterSubstantial sun) \<and> \<not> alienForm sun"
  proof -
  note h = the_incorruptible_fifth_body_rules_out_earlier_matter_under_an_alien_form_while_leaving_room_for_a_later_condition[where heaven=sun and earlierAlienForm=alienForm and laterSubstantial=laterSubstantial and laterCondition=laterOffice, OF assms]
  show ?thesis using h by blast
qed

lemma the_same_source_can_illuminate_generally_before_receiving_the_determinate_power_used_to_count_the_fourth_day:
  fixes first fourth :: "'kind"
    and sunAt :: "'kind \<Rightarrow> 'person"
    and general determinate :: "'kind \<Rightarrow> bool"
  assumes "sunAt first = sunAt fourth"
    "general first \<and> \<not> determinate first"
    "general fourth \<and> determinate fourth"
  shows "(general first \<and> general fourth \<and> first \<noteq> fourth) \<and> \<not> (\<forall> t. general t \<longrightarrow> determinate t)"
  proof -
  note h = general_illumination_on_the_first_day_can_precede_the_particular_solar_operations_of_the_fourth_without_a_second_solar_substance[where first=first and fourth=fourth and sunAt=sunAt and illuminates=general and specificPowers=determinate, OF assms]
  show ?thesis using h assms(2,3) by blast
qed

lemma placing_adam_in_paradise_gives_a_scriptural_counterexample_to_inferring_immobility_from_the_verb_of_placement:
  fixes adam lamp :: "'kind"
    and placed movable :: "'kind \<Rightarrow> bool"
  assumes "placed adam \<and> movable adam"
    "placed lamp"
  shows "(placed lamp \<and> placed adam \<and> movable adam) \<and> \<not> (\<forall> x. placed x \<longrightarrow> \<not> movable x)"
  using assms by blast

lemma making_an_indispensable_origin_prior_and_allowing_later_solar_cooperation_are_compatible_in_the_plant_example:
  fixes seedDate sunDate :: "nat"
    and originating assistsLater :: "bool"
  assumes "seedDate < sunDate"
    "originating \<longrightarrow> sunDate \<le> seedDate"
    "assistsLater"
  shows "(\<not> originating \<and> assistsLater) \<and> \<not> (assistsLater \<longrightarrow> originating)"
  using assms by (meson not_le)

lemma a_physically_smaller_moon_can_be_greater_in_appearance_and_in_the_effect_perceived_on_earth:
  fixes moon star :: "'kind"
    and intrinsic apparent effectHere :: "'kind \<Rightarrow> nat"
  assumes "intrinsic moon < intrinsic star \<and> apparent star < apparent moon \<and> effectHere star < effectHere moon"
  shows "(intrinsic moon < intrinsic star \<and> apparent star < apparent moon \<and> effectHere star < effectHere moon) \<and> \<not> (\<forall> x y. intrinsic x < intrinsic y \<longrightarrow> apparent x \<le> apparent y)"
  using assms by (meson not_le)

lemma two_different_motions_of_the_carrier_can_yield_the_same_observed_motion_of_a_luminary:
  fixes carried intrinsic :: "nat"
  assumes "0 < intrinsic"
  shows "((carried + intrinsic) + 0 = carried + intrinsic) \<and> carried \<noteq> carried + intrinsic \<and> 0 \<noteq> intrinsic"
  using assms by arith

end
