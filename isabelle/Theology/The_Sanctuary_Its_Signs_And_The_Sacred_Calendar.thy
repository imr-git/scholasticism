theory The_Sanctuary_Its_Signs_And_The_Sacred_Calendar
  imports The_Ends_And_Distinctions_Of_Mosaic_Offerings
begin

lemma pauls_denial_that_god_dwells_in_handmade_temples_excludes_a_sanctuary_only_if_every_use_for_worship_requires_such_containment:
  fixes temple :: "'b"
    and containsGod orderedToWorship :: "'b \<Rightarrow> bool"
  assumes "\<not> containsGod temple"
    "\<forall> b. orderedToWorship b \<longrightarrow> containsGod b"
  shows "\<not> orderedToWorship temple"
  using assms by blast

lemma solomons_appeal_to_the_name_and_to_prayer_in_the_dedicated_house_is_compatible_with_the_inability_of_heaven_to_contain_god:
  fixes temple heaven :: "'b"
    and containsGod manifestsName gathersPrayer servesWorship :: "'b \<Rightarrow> bool"
  assumes "\<not> containsGod heaven \<and> \<not> containsGod temple"
    "manifestsName temple \<and> gathersPrayer temple"
    "\<forall> b. manifestsName b \<longrightarrow> gathersPrayer b \<longrightarrow> servesWorship b"
  shows "(servesWorship temple \<and> \<not> containsGod temple) \<and> \<not> containsGod heaven \<and> \<not> (\<forall> b. servesWorship b \<longrightarrow> containsGod b)"
  using assms by blast

lemma the_claim_that_no_temple_should_replace_the_tent_before_christ_depends_on_identifying_a_change_of_housing_with_fulfillment_of_the_law:
  fixes timeOfSolomon :: "'t"
    and fulfilled replacedTent :: "'t \<Rightarrow> bool"
  assumes "\<not> fulfilled timeOfSolomon"
    "\<forall> t. replacedTent t \<longrightarrow> fulfilled t"
  shows "\<not> replacedTent timeOfSolomon"
  using assms by blast

lemma a_change_from_journey_to_settlement_can_explain_the_temple_before_fulfillment_of_the_law_in_christ:
  fixes wilderness solomon :: "'t"
    and settled permanentHouse fulfilled :: "'t \<Rightarrow> bool"
  assumes "\<not> settled wilderness"
    "settled solomon"
    "\<forall> t. settled t \<longrightarrow> permanentHouse t"
    "\<not> fulfilled solomon"
  shows "(permanentHouse solomon \<and> \<not> fulfilled solomon) \<and> wilderness \<noteq> solomon \<and> \<not> (\<forall> t. permanentHouse t \<longrightarrow> fulfilled t)"
  using assms by metis

lemma the_inference_from_many_christian_altars_to_many_ancient_sanctuaries_needs_the_same_rule_of_increase_in_both_covenants:
  fixes older newer :: "'c"
    and promotes allowsMany :: "'c \<Rightarrow> bool"
  assumes "promotes older \<and> promotes newer"
    "allowsMany newer"
    "\<forall> x y. promotes x \<longrightarrow> promotes y \<longrightarrow> allowsMany x \<longrightarrow> allowsMany y"
  shows "allowsMany older"
  using assms by blast

lemma one_ancient_sacrificial_sanctuary_can_coexist_with_several_synagogues_for_instruction_and_prayer:
  fixes temple synagogue other :: "'b"
    and sacrifices teaches prays :: "'b \<Rightarrow> bool"
  assumes "sacrifices temple"
    "\<forall> b. sacrifices b \<longrightarrow> b = temple"
    "(teaches synagogue \<and> prays synagogue) \<and> (teaches other \<and> prays other)"
    "synagogue \<noteq> other"
  shows "(\<forall> a b. sacrifices a \<longrightarrow> sacrifices b \<longrightarrow> a = b) \<and> (\<exists> a b. teaches a \<and> prays a \<and> teaches b \<and> prays b \<and> a \<noteq> b) \<and> sacrifices temple"
  using assms by metis

lemma divine_simplicity_excludes_a_divided_tabernacle_only_if_a_building_that_honors_a_simple_object_must_be_structurally_simple:
  fixes tent :: "'b"
    and honorsSimple undivided :: "'b \<Rightarrow> bool"
  assumes "honorsSimple tent"
    "\<forall> b. honorsSimple b \<longrightarrow> undivided b"
  shows "undivided tent"
  using assms by blast

lemma one_sanctuary_can_profess_divine_unity_while_its_distinct_parts_represent_a_division_among_things_subject_to_god:
  fixes sanctuary inner outer :: "'b"
    and spiritual corporeal :: "'t"
    and professesUnity partOfSanctuary :: "'b \<Rightarrow> bool"
    and refersTo :: "'b \<Rightarrow> 't"
    and divided :: "'b \<Rightarrow> bool"
  assumes "professesUnity sanctuary"
    "partOfSanctuary inner \<and> partOfSanctuary outer"
    "refersTo inner = spiritual \<and> refersTo outer = corporeal"
    "spiritual \<noteq> corporeal"
    "\<forall> a b. partOfSanctuary a \<longrightarrow> partOfSanctuary b \<longrightarrow> a \<noteq> b \<longrightarrow> divided sanctuary"
  shows "(professesUnity sanctuary \<and> divided sanctuary) \<and> inner \<noteq> outer"
  using assms by metis

lemma the_eastern_appearance_of_the_first_motion_implies_an_eastward_orientation_only_under_a_rule_of_facing_its_visible_sign:
  fixes east :: "'d"
    and displaysFirstMotion shouldFace :: "'d \<Rightarrow> bool"
  assumes "displaysFirstMotion east"
    "\<forall> d. displaysFirstMotion d \<longrightarrow> shouldFace d"
  shows "shouldFace east"
  using assms by blast

lemma ezekiels_worshippers_face_sunrise_with_their_backs_to_the_temple_which_explains_the_contrary_orientation_under_the_ancient_rule:
  fixes east west :: "'d"
    and facesSun marksPassion fitting :: "'d \<Rightarrow> bool"
  assumes "facesSun east"
    "\<forall> d. facesSun d \<longrightarrow> \<not> fitting d"
    "marksPassion west"
    "\<forall> d. marksPassion d \<longrightarrow> fitting d"
  shows "(\<not> fitting east \<and> fitting west) \<and> east \<noteq> west"
  using assms by metis

lemma the_commanded_sculpture_in_the_ark_contradicts_a_reading_of_exodus_twenty_that_prohibits_every_sculpture_whatever_its_use:
  fixes cherub :: "'i"
    and sculpted commanded prohibited :: "'i \<Rightarrow> bool"
  assumes "sculpted cherub \<and> commanded cherub"
    "\<forall> i. commanded i \<longrightarrow> \<not> prohibited i"
  shows "\<not> (\<forall> i. sculpted i \<longrightarrow> prohibited i)"
  using assms by blast

lemma the_two_figures_beside_the_mercy_seat_indicate_ministering_spirits_and_supply_no_image_of_the_incomprehensible_god:
  fixes invented portrait figure :: "'i"
    and seraphim cherubim :: "'n"
    and model worshipped prohibited represented commanded minister imagesGod :: "'i \<Rightarrow> bool"
    and named :: "'n \<Rightarrow> 'i \<Rightarrow> bool"
  assumes "\<not> model invented"
    "model portrait"
    "worshipped invented"
    "worshipped portrait"
    "\<forall> x. worshipped x \<longrightarrow> prohibited x"
    "commanded figure"
    "represented figure"
    "\<forall> x. commanded x \<longrightarrow> \<not> prohibited x"
    "named seraphim figure"
    "named cherubim figure"
    "seraphim \<noteq> cherubim"
    "minister figure"
    "\<forall> x. minister x \<longrightarrow> \<not> imagesGod x"
  shows "(minister figure \<and> \<not> imagesGod figure \<and> \<not> worshipped figure) \<and> (named cherubim figure \<and> named seraphim figure) \<and> \<not> (\<forall> x. represented x \<longrightarrow> prohibited x)"
proof -
  note signs = the_sanctuary_image_named_differently_in_aquinas_and_exodus_still_supplies_a_counterexample_to_prohibiting_all_representation[where invented=invented and portrait=portrait and image=figure and hasModel=model and forWorship=worshipped and usedLabel=named and seraphim=seraphim and cherubim=cherubim and prohibited=prohibited and commanded=commanded and represented=represented, OF assms(1-11)]
  from signs assms(12,13) show ?thesis by blast
qed

lemma the_alleged_contradiction_between_two_altars_requires_the_first_material_prescription_to_bind_every_later_setting:
  fixes tabernacleAltar :: "'b"
    and altar madeOfEarth :: "'b \<Rightarrow> bool"
  assumes "altar tabernacleAltar \<and> \<not> madeOfEarth tabernacleAltar"
  shows "\<not> (\<forall> b. altar b \<longrightarrow> madeOfEarth b)"
  using assms by blast

lemma the_public_bronze_altar_and_the_gold_altar_seen_by_priests_have_different_audiences_under_a_common_precaution_about_idolatry:
  fixes bronze gold :: "'b"
    and publicView goldSurface priestView :: "'b \<Rightarrow> bool"
  assumes "publicView bronze \<and> \<not> goldSurface bronze"
    "priestView gold \<and> goldSurface gold"
    "\<forall> b. publicView b \<longrightarrow> \<not> goldSurface b"
  shows "(publicView bronze \<and> priestView gold \<and> \<not> publicView gold) \<and> bronze \<noteq> gold \<and> \<not> (\<forall> b. priestView b \<longrightarrow> publicView b)"
  using assms by metis

lemma one_covering_sufficient_for_shelter_makes_additional_coverings_superfluous_only_if_shelter_is_the_whole_purpose:
  fixes added :: "'l"
    and requiredForShelter servesFurtherEnd :: "'l \<Rightarrow> bool"
  assumes "\<not> requiredForShelter added"
    "\<forall> l. servesFurtherEnd l \<longrightarrow> requiredForShelter l"
  shows "\<not> servesFurtherEnd added"
  using assms by blast

lemma an_interior_hanging_can_serve_ornament_while_an_exterior_cover_serves_protection_so_one_sheltering_layer_does_not_exhaust_the_design:
  fixes hanging outerCover :: "'l"
    and adorns shieldsWeather useful :: "'l \<Rightarrow> bool"
  assumes "adorns hanging \<and> \<not> shieldsWeather hanging"
    "shieldsWeather outerCover"
    "\<forall> l. adorns l \<or> shieldsWeather l \<longrightarrow> useful l"
  shows "(useful hanging \<and> useful outerCover) \<and> hanging \<noteq> outerCover \<and> \<not> (\<forall> l. useful l \<longrightarrow> shieldsWeather l)"
  using assms by metis

lemma the_absence_of_a_soul_from_a_vessel_excludes_its_consecration_if_the_sign_itself_must_possess_the_interior_holiness_it_signifies:
  fixes vessel :: "'b"
    and living hasInteriorHoliness consecrated :: "'b \<Rightarrow> bool"
  assumes "\<not> living vessel"
    "\<forall> b. hasInteriorHoliness b \<longrightarrow> living b"
    "\<forall> b. consecrated b \<longrightarrow> hasInteriorHoliness b"
  shows "\<not> consecrated vessel"
  using assms by blast

lemma the_tabernacle_vessel_can_be_dedicated_while_the_living_church_is_the_subject_of_the_sanctification_it_figures:
  fixes vessel offering people :: "'b"
    and dedicated sacred instrument sacrificed living inward :: "'b \<Rightarrow> bool"
    and figures :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
  assumes "dedicated vessel \<and> instrument vessel"
    "sacrificed offering"
    "\<forall> b. dedicated b \<longrightarrow> sacred b"
    "\<forall> b. instrument b \<longrightarrow> \<not> sacrificed b"
    "\<not> living vessel"
    "inward people"
    "\<forall> b. inward b \<longrightarrow> living b"
    "figures vessel people"
  shows "(sacred vessel \<and> \<not> sacrificed vessel \<and> \<not> inward vessel) \<and> (figures vessel people \<and> living people \<and> vessel \<noteq> people)"
proof -
  note frame = the_alternative_verbs_for_the_tabernacle_vessels_support_their_dedication_without_making_each_vessel_a_sacrificial_offering[where vessel=vessel and offering=offering and dedicated=dedicated and sacred=sacred and instrument=instrument and sacrificed=sacrificed, OF assms(1-4)]
  from frame assms(5-8) show ?thesis by metis
qed

lemma the_psalmists_continual_praise_eliminates_distinguished_festival_days_only_if_all_times_for_praise_are_alike_in_calendar_status:
  fixes sabbath weekday :: "'d"
    and forPraise feast :: "'d \<Rightarrow> bool"
  assumes "\<forall> d. forPraise d"
    "feast sabbath"
    "\<forall> a b. forPraise a \<longrightarrow> forPraise b \<longrightarrow> feast a \<longrightarrow> feast b"
  shows "feast weekday"
  using assms by blast

datatype law_festival = DailyGift | WeeklySabbath | NewMoon | PaschalFeast | PentecostFeast | TrumpetFeast | ExpiationFeast | BoothsFeast | EighthAssembly
datatype law_interval = ContinualTime | WeeklyTime | MonthlyTime | AnnualTime
definition periodic_list :: "law_festival list" where
 "periodic_list = [WeeklySabbath, NewMoon, PaschalFeast, PentecostFeast, TrumpetFeast, ExpiationFeast, BoothsFeast]"
fun festival_interval :: "law_festival \<Rightarrow> law_interval" where
  "festival_interval DailyGift = ContinualTime"
| "festival_interval WeeklySabbath = WeeklyTime"
| "festival_interval NewMoon = MonthlyTime"
| "festival_interval _ = AnnualTime"

lemma the_seven_periodic_solemnities_counted_in_the_reply_have_one_weekly_one_monthly_and_five_yearly_members_apart_from_the_continual_offering_and_the_appended_assembly:
 "length periodic_list = 7 \<and> map festival_interval periodic_list = [WeeklyTime, MonthlyTime, AnnualTime, AnnualTime, AnnualTime, AnnualTime, AnnualTime] \<and>
  DailyGift \<notin> set periodic_list \<and> EighthAssembly \<notin> set periodic_list \<and>
  festival_interval DailyGift = ContinualTime \<and> festival_interval EighthAssembly = AnnualTime"
 by (simp add: periodic_list_def)

lemma the_instruction_to_follow_the_pattern_on_the_mountain_gives_the_sanctuary_a_reason_in_its_relation_to_heavenly_things:
  fixes sanctuary :: "'b"
    and pattern :: "'p"
    and follows images :: "'b \<Rightarrow> 'p \<Rightarrow> bool"
    and heavenlyPattern :: "'p \<Rightarrow> bool"
    and hasReason :: "'b \<Rightarrow> bool"
  assumes "follows sanctuary pattern"
    "heavenlyPattern pattern"
    "\<forall> b p. follows b p \<longrightarrow> heavenlyPattern p \<longrightarrow> images b p"
    "\<forall> b p. images b p \<longrightarrow> hasReason b"
  shows "images sanctuary pattern \<and> hasReason sanctuary"
  using assms by blast

lemma reverence_for_a_set_apart_site_and_a_determinate_resemblance_to_what_it_figures_give_independent_purposes_for_designating_the_sanctuary:
  fixes sanctuary :: "'b"
    and mystery :: "'t"
    and setApart evokesReverence hasFiguralReason :: "'b \<Rightarrow> bool"
    and resembles figures :: "'b \<Rightarrow> 't \<Rightarrow> bool"
  assumes "setApart sanctuary"
    "\<forall> b. setApart b \<longrightarrow> evokesReverence b"
    "figures sanctuary mystery"
    "\<forall> b t. figures b t \<longrightarrow> resembles b t"
    "\<forall> b t. figures b t \<longrightarrow> resembles b t \<longrightarrow> hasFiguralReason b"
  shows "evokesReverence sanctuary \<and> resembles sanctuary mystery \<and> hasFiguralReason sanctuary"
  using assms by blast

end
