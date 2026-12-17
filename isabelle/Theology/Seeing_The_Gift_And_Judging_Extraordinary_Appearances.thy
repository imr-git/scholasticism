theory Seeing_The_Gift_And_Judging_Extraordinary_Appearances
  imports Faith_In_Its_Subjects Place_Movement_And_The_Cessation_Of_A_Relation
begin

lemma removing_a_veil_would_enable_direct_sight_only_if_occlusion_were_the_whole_obstacle:
  fixes glorified :: "'o"
    and clearsVeil directlySees :: "'o \<Rightarrow> bool"
  assumes "clearsVeil glorified"
    "\<forall> e. clearsVeil e \<longrightarrow> directlySees e"
  shows "directlySees glorified"
  using assms by blast

lemma the_absence_of_a_direct_optical_relation_through_christs_own_qualities_survives_a_hypothetical_removal_of_occlusion:
  fixes body :: "'r"
    and opticallyAvailable actsThroughOwnQualities :: "'r \<Rightarrow> bool"
  assumes "\<not> actsThroughOwnQualities body"
    "\<forall> r. opticallyAvailable r \<longrightarrow> actsThroughOwnQualities r"
  shows "\<not> opticallyAvailable body"
  by (rule a_substance_under_alien_accidents_lies_beyond_the_proper_object_of_bodily_sight[where object=body and directlySightAvailable=opticallyAvailable and appearsThroughOwnQualities=actsThroughOwnQualities, OF assms(1-2)])

lemma the_appeal_to_glorified_conformity_transfers_christs_self_sight_only_if_that_feature_is_common_to_all_glorified_eyes:
  fixes christ saint :: "'o"
    and glorified seesUnder :: "'o \<Rightarrow> bool"
  assumes "glorified christ \<and> glorified saint"
    "seesUnder christ"
    "\<forall> x y. glorified x \<longrightarrow> glorified y \<longrightarrow> seesUnder x \<longrightarrow> seesUnder y"
  shows "seesUnder saint"
  using assms by blast

lemma seeing_ones_own_body_is_distinct_from_seeing_the_manner_in_which_it_is_sacramentally_present:
  fixes christ saint :: "'o"
    and seesPerson seesMode itselfPresent :: "'o \<Rightarrow> bool"
  assumes "seesPerson christ"
    "\<not> seesMode christ"
    "itselfPresent christ"
    "\<not> itselfPresent saint"
  shows "(seesPerson christ \<and> \<not> seesMode christ) \<and> christ \<noteq> saint \<and> \<not> (\<forall> e. seesPerson e \<longrightarrow> seesMode e)"
  using assms by metis

lemma equality_with_angels_would_extend_to_bodily_vision_only_if_their_knowledge_were_itself_bodily:
  fixes angel risen :: "'a"
    and recognizes seesBodily :: "'a \<Rightarrow> bool"
  assumes "recognizes angel"
    "\<forall> a. recognizes a \<longrightarrow> seesBodily a"
    "seesBodily angel \<longrightarrow> seesBodily risen"
  shows "seesBodily risen"
  using assms by blast

lemma knowledge_attributed_to_an_angel_does_not_supply_an_example_of_a_bodily_eye_seeing_the_sacramental_mode:
  fixes angel :: "'a"
    and recognizes bodilyEye seesBodily :: "'a \<Rightarrow> bool"
  assumes "recognizes angel"
    "\<not> bodilyEye angel"
    "\<forall> a. seesBodily a \<longrightarrow> bodilyEye a"
  shows "recognizes angel \<and> \<not> (\<forall> a. recognizes a \<longrightarrow> seesBodily a)"
  using assms by blast

lemma seeing_the_king_in_his_beauty_excludes_a_simultaneous_second_visible_form_on_the_counterauthoritys_criterion:
  fixes proper sacramental :: "'f"
    and seenBySameEye :: "'f \<Rightarrow> bool"
  assumes "seenBySameEye proper"
    "\<forall> x y. seenBySameEye x \<longrightarrow> seenBySameEye y \<longrightarrow> x = y"
    "proper \<noteq> sacramental"
  shows "\<not> seenBySameEye sacramental"
  using assms by blast

lemma intellectual_assent_produced_by_signs_can_differ_from_the_willing_faith_and_the_beatific_vision_of_the_just:
  fixes demon :: "'p"
    and seesSigns assents lovesTruth praisedFaith :: "'p \<Rightarrow> bool"
  assumes "seesSigns demon"
    "\<forall> p. seesSigns p \<longrightarrow> assents p"
    "\<not> lovesTruth demon"
    "\<forall> p. praisedFaith p \<longrightarrow> lovesTruth p"
  shows "assents demon \<and> \<not> praisedFaith demon"
  by (rule recognition_of_signs_differs_from_willing_faith[where seesSigns=seesSigns and assents=assents and lovesTruth=lovesTruth and praisedFaith=praisedFaith and demon=demon, OF assms(1-4)])

lemma loss_of_the_ordinary_visual_appearance_would_end_presence_only_if_it_were_loss_of_the_constitutive_species:
  fixes event :: "'e"
    and changedLook speciesCease giftPresent :: "'e \<Rightarrow> bool"
  assumes "changedLook event"
    "\<forall> e. changedLook e \<longrightarrow> speciesCease e"
    "\<forall> e. speciesCease e \<longrightarrow> \<not> giftPresent e"
  shows "\<not> giftPresent event"
  using assms by blast

lemma remaining_dimensions_can_sustain_presence_even_where_some_visible_features_have_changed:
  fixes event :: "'e"
    and dimensions altered present :: "'e \<Rightarrow> bool"
  assumes "dimensions event"
    "altered event"
    "\<forall> e. dimensions e \<longrightarrow> present e"
  shows "altered event \<and> present event"
  by (rule an_extraordinary_appearance_can_change_what_is_seen_while_the_sacramental_dimensions_remain[where caseOfAppearance=event and dimensionsRemain=dimensions and alteredVisibleForm=altered and sacramentalPresence=present, OF assms(1-3)])

lemma excluding_both_available_appearances_would_exclude_presence_if_the_two_were_the_only_possible_ways_of_appearing:
  fixes properForm familiarSign realPresence :: "bool"
  assumes "realPresence \<longrightarrow> properForm \<or> familiarSign"
    "\<not> properForm"
    "\<not> familiarSign"
  shows "\<not> realPresence"
  using assms by blast

lemma the_observer_or_the_remaining_dimensions_can_account_for_an_extraordinary_appearance_without_its_being_christs_own_form:
  fixes event :: "'e"
    and observerChanged objectiveChange ownForm :: "'e \<Rightarrow> bool"
  assumes "observerChanged event \<or> objectiveChange event"
    "\<forall> e. observerChanged e \<longrightarrow> \<not> ownForm e"
    "\<forall> e. objectiveChange e \<longrightarrow> \<not> ownForm e"
  shows "\<not> ownForm event"
  using assms by blast

lemma requiring_a_new_consecration_of_every_new_appearance_would_exclude_presence_under_that_appearance:
  fixes newLook :: "'f"
    and independentlyConsecrated giftPresentUnder :: "'f \<Rightarrow> bool"
  assumes "\<not> independentlyConsecrated newLook"
    "\<forall> f. giftPresentUnder f \<longrightarrow> independentlyConsecrated f"
  shows "\<not> giftPresentUnder newLook"
  using assms by blast

lemma altered_color_and_one_continuing_dimensional_base_allow_a_continuous_consecrated_sign:
  fixes before after :: "'t"
    and dimensions :: "'t \<Rightarrow> 'q"
    and color :: "'t \<Rightarrow> 'c"
    and consecratedBase :: "'q \<Rightarrow> bool"
  assumes "dimensions before = dimensions after"
    "color before \<noteq> color after"
    "consecratedBase (dimensions before)"
  shows "consecratedBase (dimensions after) \<and> color before \<noteq> color after"
  using assms by metis

lemma the_argument_from_continued_adoration_depends_on_the_propriety_of_that_adoration:
  fixes appearance :: "'e"
    and exhibited appropriate christPresent :: "'e \<Rightarrow> bool"
  assumes "exhibited appearance"
    "appropriate appearance"
    "\<forall> e. exhibited e \<longrightarrow> appropriate e \<longrightarrow> christPresent e"
  shows "christPresent appearance"
  using assms by blast

lemma an_enacted_appearance_can_signify_the_truth_of_presence_without_asserting_identity_with_the_form_seen:
  fixes figure :: "'f"
    and present picturedIdentity :: "'c"
    and intended :: "'f \<Rightarrow> 'c"
    and asserted :: "'f \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "intended figure = present"
    "\<forall> f c. asserted f c \<longleftrightarrow> intended f = c"
    "present \<noteq> picturedIdentity"
  shows "asserted figure present \<and> \<not> asserted figure picturedIdentity"
  by (rule the_action_on_the_emmaus_road_can_signify_the_disciples_estrangement_without_asserting_a_false_identity[where figure=figure and estrangement=present and stranger=picturedIdentity and intended=intended and asserted=asserted, OF assms(1-3)])

end
