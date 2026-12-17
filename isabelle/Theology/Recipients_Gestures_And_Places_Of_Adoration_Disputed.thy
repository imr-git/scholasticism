theory Recipients_Gestures_And_Places_Of_Adoration_Disputed
  imports Merit_Mercy_And_The_Order_Of_Thanksgiving_Disputed Adoration_And_Signs
begin

lemma nathans_bow_before_david_shows_that_the_outward_gesture_has_a_human_recipient_in_the_narrative:
  fixes receivesOutwardBow :: "'p \<Rightarrow> bool"
    and david god :: "'p"
  assumes "receivesOutwardBow david"
    "david \<noteq> god"
  shows "\<not> (\<forall> p. receivesOutwardBow p \<longrightarrow> p = god)"
  using assms by blast

lemma the_contrast_between_majesty_and_beatitude_requires_that_the_two_grounds_of_reverence_be_exclusive:
  fixes supremeMajesty sourceOfBeatitude :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "supremeMajesty god"
    "sourceOfBeatitude god"
  shows "\<not> (\<forall> p. supremeMajesty p \<longrightarrow> \<not> sourceOfBeatitude p)"
  using assms by blast

lemma the_objection_from_three_genuflections_requires_a_new_kind_of_worship_for_each_gesture:
  fixes kindOfWorship :: "'a \<Rightarrow> 'k"
    and firstBow secondBow :: "'a"
  assumes "firstBow \<noteq> secondBow"
    "\<forall> a b. kindOfWorship a = kindOfWorship b \<longrightarrow> a = b"
  shows "kindOfWorship firstBow \<noteq> kindOfWorship secondBow"
  using assms by blast

lemma matthews_command_joins_adoration_of_god_and_service_due_to_god_alone:
  fixes commandedToAdore dueExclusiveService :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "commandedToAdore god"
    "dueExclusiveService god"
  shows "\<exists> p. commandedToAdore p \<and> dueExclusiveService p"
  using assms by blast

lemma an_outward_bow_to_david_does_not_entail_the_sacrifice_aquinas_reserves_to_god:
  fixes receivesOutwardBow dueSacrifice :: "'p \<Rightarrow> bool"
    and david god :: "'p"
  assumes "receivesOutwardBow david"
    "david \<noteq> god"
    "\<forall> p. dueSacrifice p \<longrightarrow> p = god"
  shows "receivesOutwardBow david \<and> \<not> dueSacrifice david"
  using assms by blast

lemma being_the_good_in_whom_one_is_blessed_can_be_included_under_divine_majesty:
  fixes divineExcellence includedUnderMajesty :: "'e \<Rightarrow> bool"
    and sourceOfBeatitude :: "'e"
  assumes "divineExcellence sourceOfBeatitude"
    "\<forall> e. divineExcellence e \<longrightarrow> includedUnderMajesty e"
  shows "includedUnderMajesty sourceOfBeatitude"
  using assms by blast

datatype invocation_gesture = First_Bow | Second_Bow | Third_Bow

lemma three_distinct_genuflections_can_express_one_ground_of_divine_honor:
  "\<exists>groundOfHonor :: invocation_gesture \<Rightarrow> unit.
    First_Bow \<noteq> Second_Bow \<and> Second_Bow \<noteq> Third_Bow \<and>
    First_Bow \<noteq> Third_Bow \<and> (\<forall>a b. groundOfHonor a = groundOfHonor b)"
  by (rule exI[of _ "\<lambda>_. ()"], simp)

lemma the_johannine_objection_excludes_a_bodily_gesture_only_if_nothing_bodily_can_be_done_in_spirit:
  fixes adoration inSpirit bodily :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. adoration a \<longrightarrow> inSpirit a"
    "\<forall> a. inSpirit a \<longrightarrow> \<not> bodily a"
  shows "\<forall> a. adoration a \<longrightarrow> \<not> bodily a"
  using assms by blast

lemma the_derivation_from_prayer_supports_interior_primacy_while_leaving_secondary_expression_open:
  fixes analogousToPrayer interiorPrincipal :: "'a \<Rightarrow> bool"
    and adoration :: "'a"
  assumes "analogousToPrayer adoration"
    "\<forall> a. analogousToPrayer a \<longrightarrow> interiorPrincipal a"
  shows "interiorPrincipal adoration"
  using assms by blast

lemma the_objection_from_sense_assumes_every_bodily_sign_must_sensibly_apprehend_the_divine_object:
  fixes servesAdoration throughSenseReachesGod :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "\<not> throughSenseReachesGod gesture"
    "\<forall> a. servesAdoration a \<longrightarrow> throughSenseReachesGod a"
  shows "\<not> servesAdoration gesture"
  using assms by blast

lemma the_gloss_on_exodus_distinguishes_inward_affection_from_visible_adoration:
  fixes visibleGesture calledAdoration :: "'a \<Rightarrow> bool"
    and outwardAct :: "'a"
  assumes "visibleGesture outwardAct"
    "calledAdoration outwardAct"
  shows "\<exists> a. calledAdoration a \<and> visibleGesture a"
  using assms by blast

lemma an_exterior_gesture_can_proceed_from_and_be_directed_back_to_spiritual_devotion:
  fixes bodily proceedsFromDevotion directedToDevotion inSpirit :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "bodily gesture"
    "proceedsFromDevotion gesture"
    "directedToDevotion gesture"
    "\<forall> a. proceedsFromDevotion a \<longrightarrow> directedToDevotion a \<longrightarrow> inSpirit a"
  shows "bodily gesture \<and> inSpirit gesture"
  using assms by blast

lemma bodily_humility_can_express_interior_reverence_as_spoken_words_express_inward_prayer:
  fixes expresses :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and voice bow :: "'a"
    and inwardPrayer inwardReverence :: "'g"
  assumes "expresses voice inwardPrayer"
    "expresses bow inwardReverence"
  shows "(\<exists> a. expresses a inwardPrayer) \<and> (\<exists> a. expresses a inwardReverence)"
  using assms by blast

lemma the_perceived_sign_can_guide_the_mind_to_reverence_without_a_sensory_apprehension_of_god:
  fixes perceived evokesAttention :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and inwardReverence :: "'p \<Rightarrow> bool"
    and worshipper :: "'p"
    and gesture :: "'s"
  assumes "perceived worshipper gesture"
    "\<forall> p s. perceived p s \<longrightarrow> evokesAttention p s"
    "\<forall> p s. evokesAttention p s \<longrightarrow> inwardReverence p"
  shows "inwardReverence worshipper"
  using assms by (rule the_sensible_gesture_can_recall_the_worshipper_to_inner_reverence)

lemma johns_rejection_of_gerizim_and_jerusalem_as_exclusive_locations_does_not_itself_cover_every_candidate:
  fixes necessarySite :: "'l \<Rightarrow> bool"
    and gerizim jerusalem :: "'l"
  assumes "\<not> necessarySite gerizim"
    "\<not> necessarySite jerusalem"
    "\<forall> l. necessarySite l \<longrightarrow> necessarySite gerizim \<or> necessarySite jerusalem"
  shows "\<forall> l. \<not> necessarySite l"
  using assms by blast

lemma the_objection_from_omnipresence_assumes_a_fitting_place_of_worship_would_confine_god:
  fixes fittingPlace confinesGod :: "'l \<Rightarrow> bool"
  assumes "\<forall> l. \<not> confinesGod l"
    "\<forall> l. fittingPlace l \<longrightarrow> confinesGod l"
  shows "\<forall> l. \<not> fittingPlace l"
  using assms by blast

lemma worship_of_the_same_god_in_both_testaments_requires_the_same_compass_direction_only_under_an_added_rule:
  fixes recipient :: "'r \<Rightarrow> 'p"
    and orientation :: "'r \<Rightarrow> 'd"
    and oldRite newRite :: "'r"
  assumes "recipient oldRite = recipient newRite"
    "\<forall> a b. recipient a = recipient b \<longrightarrow> orientation a = orientation b"
  shows "orientation oldRite = orientation newRite"
  using assms by blast

lemma the_house_of_prayer_in_isaiah_is_a_particular_place_associated_with_prayer:
  fixes calledHouseOfPrayer fittingPlace :: "'l \<Rightarrow> bool"
    and house :: "'l"
  assumes "calledHouseOfPrayer house"
    "\<forall> l. calledHouseOfPrayer l \<longrightarrow> fittingPlace l"
  shows "\<exists> l. calledHouseOfPrayer l \<and> fittingPlace l"
  using assms by blast

lemma the_every_place_reading_of_malachi_removes_a_monopoly_of_worship_from_a_single_shrine:
  fixes mayWorshipAt :: "'l \<Rightarrow> bool"
    and shrine elsewhere :: "'l"
  assumes "mayWorshipAt elsewhere"
    "elsewhere \<noteq> shrine"
  shows "\<not> (\<forall> l. mayWorshipAt l \<longrightarrow> l = shrine)"
  using assms by blast

lemma choosing_a_place_for_the_worshippers_does_not_limit_the_divine_object_to_their_location:
  fixes locatedAt objectConfinedTo :: "'a \<Rightarrow> 'l \<Rightarrow> bool"
    and gesture :: "'a"
    and place :: "'l"
  assumes "locatedAt gesture place"
    "\<forall> l. \<not> objectConfinedTo gesture l"
  shows "\<not> (\<forall> a l. locatedAt a l \<longrightarrow> objectConfinedTo a l)"
  using assms by (rule location_of_a_bodily_sign_does_not_locate_its_divine_object)

lemma paradise_and_the_image_of_coming_light_can_support_one_liturgical_orientation_under_distinct_readings:
  fixes pointsTowardParadise figuresComingLight :: "'d \<Rightarrow> bool"
    and east :: "'d"
  assumes "pointsTowardParadise east"
    "figuresComingLight east"
  shows "\<exists> d. pointsTowardParadise d \<and> figuresComingLight d"
  using assms by blast

end
