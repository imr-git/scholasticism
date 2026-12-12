theory The_Two_Senses_Of_Heaven_And_The_Two_Witnesses_At_Bethlehem
  imports Familiar_Signs_And_The_Order_Of_First_Fruits
begin

lemma the_sermons_star_shining_from_heaven_proves_membership_among_celestial_bodies_only_on_a_restricted_meaning_of_heaven:
  fixes star :: "'s"
    and fromHeaven celestial :: "'s \<Rightarrow> bool"
  assumes "fromHeaven star"
    "\<forall> s. fromHeaven s \<longrightarrow> celestial s"
  shows "celestial star"
  using assms by blast

lemma the_birds_of_heaven_supply_a_scriptural_case_of_heaven_naming_the_air:
  fixes birds :: "'u"
    and usesHeaven designatesAir designatesStellar :: "'u \<Rightarrow> bool"
  assumes "usesHeaven birds \<and> designatesAir birds"
    "\<forall> u. designatesAir u \<longrightarrow> \<not> designatesStellar u"
  shows "(\<exists> u. usesHeaven u \<and> designatesAir u) \<and> \<not> (\<forall> u. usesHeaven u \<longrightarrow> designatesStellar u)"
  using assms by blast

lemma common_signification_as_the_language_of_heaven_yields_common_origin_only_if_every_sign_with_that_function_belongs_to_the_same_order:
  fixes angel star :: "'s"
    and heavenlySpeech belongsToHeavens :: "'s \<Rightarrow> bool"
  assumes "heavenlySpeech angel \<and> belongsToHeavens angel"
    "heavenlySpeech star"
    "\<forall> x y. heavenlySpeech x \<longrightarrow> belongsToHeavens x \<longrightarrow> heavenlySpeech y \<longrightarrow> belongsToHeavens y"
  shows "belongsToHeavens star"
  using assms by blast

lemma the_ministry_of_a_heavenly_angel_and_the_stability_ascribed_to_a_heavenly_star_make_the_two_analogies_diverge:
  fixes angel star :: "'s"
    and celestialAngel celestialStar descends :: "'s \<Rightarrow> bool"
  assumes "celestialAngel angel \<and> descends angel"
    "descends star"
    "\<forall> s. celestialStar s \<longrightarrow> \<not> descends s"
  shows "(celestialAngel angel \<and> descends angel) \<and> \<not> celestialStar star"
  using assms by blast

lemma excluding_comets_from_signs_of_royal_birth_leaves_a_celestial_star_only_if_the_two_classes_exhaust_the_possibilities:
  fixes star :: "'s"
    and comet celestial indicatesBirth :: "'s \<Rightarrow> bool"
  assumes "indicatesBirth star"
    "\<forall> s. comet s \<longrightarrow> \<not> indicatesBirth s"
    "comet star \<or> celestial star"
  shows "celestial star"
  using assms by blast

lemma sharing_an_interpretive_signification_with_comets_does_not_require_membership_among_comets:
  fixes star :: "'s"
    and comet regularCourse signifiesKingdoms :: "'s \<Rightarrow> bool"
  assumes "\<not> regularCourse star"
    "\<forall> s. comet s \<longrightarrow> regularCourse s"
    "signifiesKingdoms star"
  shows "(signifiesKingdoms star \<and> \<not> comet star) \<and> \<not> (\<forall> s. signifiesKingdoms s \<longrightarrow> comet s)"
  using assms by blast

lemma the_new_sign_at_a_new_birth_is_distinguished_from_the_stars_that_keep_their_course_from_the_beginning:
  fixes sign :: "'s"
    and inOriginalOrder newlyGiven :: "'s \<Rightarrow> bool"
  assumes "newlyGiven sign"
    "\<forall> s. inOriginalOrder s \<longrightarrow> \<not> newlyGiven s"
  shows "newlyGiven sign \<and> \<not> inOriginalOrder sign"
  using assms by blast

lemma discriminating_one_house_and_the_reported_stopping_of_the_sign_supply_two_distinct_tests_within_chrysostoms_argument:
  fixes star :: "'s"
    and ordinary indicatesHouse stopsForTravelers :: "'s \<Rightarrow> bool"
  assumes "indicatesHouse star \<and> stopsForTravelers star"
    "\<forall> s. ordinary s \<longrightarrow> \<not> indicatesHouse s"
    "\<forall> s. ordinary s \<longrightarrow> \<not> stopsForTravelers s"
  shows "(\<not> ordinary star \<and> \<not> (\<forall> s. stopsForTravelers s \<longrightarrow> ordinary s)) \<and> (\<not> (\<forall> s. indicatesHouse s \<longrightarrow> ordinary s))"
proof -
  from assms(1) have guide: "indicatesHouse star" by blast
  have excluded: "\<not> ordinary star" by (rule a_sign_with_behavior_excluded_by_ordinary_stars_is_not_an_ordinary_star[where star=star and ordinaryStar=ordinary and guidesToOneHouse=indicatesHouse, OF guide assms(2)])
  from excluded assms(1,3) show ?thesis by blast
qed

lemma foreigners_would_owe_no_such_reverence_to_a_king_if_allegiance_as_a_local_subject_were_its_only_ground:
  fixes magus :: "'p"
    and subject reveresRightly :: "'p \<Rightarrow> bool"
  assumes "\<not> subject magus"
    "\<forall> p. reveresRightly p \<longrightarrow> subject p"
  shows "\<not> reveresRightly magus"
  using assms by blast

lemma the_failure_to_seek_other_jewish_kings_while_seeking_this_one_excludes_local_royalty_as_a_sufficient_explanation_of_the_magis_action:
  fixes earlier christ :: "'p"
    and jewishKing soughtForWorship :: "'p \<Rightarrow> bool"
  assumes "jewishKing earlier \<and> \<not> soughtForWorship earlier"
    "jewishKing christ \<and> soughtForWorship christ"
  shows "(\<exists> p. jewishKing p \<and> soughtForWorship p) \<and> \<not> (\<forall> p. jewishKing p \<longrightarrow> soughtForWorship p)"
  using assms by blast

lemma the_objection_judges_the_public_announcement_imprudent_by_assuming_every_announcement_of_another_king_during_a_reign_is_foolish:
  fixes announcement :: "'a"
    and whileKingLives namesAnother foolish :: "'a \<Rightarrow> bool"
  assumes "whileKingLives announcement"
    "namesAnother announcement"
    "\<forall> a. whileKingLives a \<longrightarrow> namesAnother a \<longrightarrow> foolish a"
  shows "foolish announcement"
  using assms by blast

lemma confession_in_the_presence_of_an_earthly_ruler_figures_constancy_before_the_future_king_has_been_seen:
  fixes magus :: "'p"
    and professes hasSeen yieldsToFear :: "'p \<Rightarrow> bool"
  assumes "professes magus \<and> \<not> hasSeen magus"
    "\<not> yieldsToFear magus"
  shows "(professes magus \<and> \<not> yieldsToFear magus) \<and> \<not> (\<forall> p. professes p \<longrightarrow> hasSeen p)"
  using assms by blast

lemma a_more_certain_heavenly_sign_would_make_human_testimony_pointless_only_if_it_already_resolved_the_precise_information_sought:
  fixes star report :: "'s"
    and moreCertain :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and fixesLocation :: "'s \<Rightarrow> bool"
    and needsFurther :: "bool"
  assumes "moreCertain star report"
    "\<forall> s r. moreCertain s r \<longrightarrow> fixesLocation s"
    "fixesLocation star \<longrightarrow> \<not> needsFurther"
  shows "\<not> needsFurther"
  using assms by blast

lemma the_witness_of_micah_about_bethlehem_and_the_sign_of_the_star_can_contribute_different_information_about_one_child:
  fixes ruler child :: "'p"
    and bethlehem :: "'c"
    and comesFrom :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and governs signOfBirth :: "'p \<Rightarrow> bool"
  assumes "comesFrom ruler bethlehem \<and> governs ruler"
    "ruler = child"
    "signOfBirth child"
  shows "signOfBirth child \<and> comesFrom child bethlehem \<and> governs child"
proof -
  have city: "comesFrom child bethlehem \<and> governs child" by (rule micahs_ruler_coming_from_bethlehem_supplies_the_place_once_the_promised_ruler_is_identified[where ruler=ruler and christ=child and bethlehem=bethlehem and comesFrom=comesFrom and governsIsrael=governs, OF assms(1,2)])
  from city assms(3) show ?thesis by blast
qed

lemma gifts_to_the_infant_would_be_inappropriate_if_their_recipient_had_to_display_current_earthly_splendor:
  fixes child :: "'p"
    and outwardSplendor owedGifts :: "'p \<Rightarrow> bool"
  assumes "\<not> outwardSplendor child"
    "\<forall> p. owedGifts p \<longrightarrow> outwardSplendor p"
  shows "\<not> owedGifts child"
  using assms by blast

lemma one_offering_can_receive_a_christological_and_a_moral_interpretation_without_identifying_the_two_significations:
  fixes incense :: "'g"
    and deity prayer :: "'m"
    and christological moral :: "'g \<Rightarrow> 'm"
  assumes "christological incense = deity"
    "moral incense = prayer"
    "deity \<noteq> prayer"
  shows "christological incense \<noteq> moral incense \<and> \<not> (\<forall> g. christological g = moral g)"
  using assms by auto

lemma isaiahs_nations_coming_by_divine_light_supply_the_magi_as_an_instance_once_their_direction_is_attributed_to_divine_light:
  fixes magi :: "'p"
    and followsLight divinelyGuided erroneous :: "'p \<Rightarrow> bool"
  assumes "followsLight magi"
    "\<forall> p. followsLight p \<longrightarrow> divinelyGuided p"
    "\<forall> p. divinelyGuided p \<longrightarrow> \<not> erroneous p"
  shows "divinelyGuided magi \<and> \<not> erroneous magi"
  using assms by blast

end
