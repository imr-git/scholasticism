theory The_Sign_Alone_And_Union_By_Faith_Or_Vision
  imports Aquinas_TertiaEucharisticParticipation Those_For_Whom_One_Offers_And_The_Two_Effects_In_Reception
begin

lemma the_inference_from_spiritual_rebirth_to_spiritual_food_presupposes_that_the_two_rites_have_the_same_distinctions_of_use:
  fixes baptism eucharist :: "'r"
    and spiritual admitsTwo :: "'r \<Rightarrow> bool"
  assumes "spiritual baptism"
    "spiritual eucharist"
    "\<not> admitsTwo baptism"
    "\<forall> r s. spiritual r \<longrightarrow> spiritual s \<longrightarrow> admitsTwo r \<longrightarrow> admitsTwo s"
  shows "\<not> admitsTwo eucharist"
  using assms by blast

lemma receiving_a_baptismal_character_and_attaining_the_full_effect_of_the_rite_have_different_extensions:
  fixes baptized :: "'p"
    and received imprinted graced :: "'p \<Rightarrow> bool"
  assumes "received baptized"
    "\<forall> p. received p \<longrightarrow> imprinted p"
    "\<not> graced baptized"
  shows "imprinted baptized \<and> \<not> (\<forall> p. imprinted p \<longrightarrow> graced p)"
  using assms by blast

lemma taking_every_sacramental_eating_as_attaining_its_end_would_exclude_a_case_of_merely_outward_eating:
  fixes outward ordered attains :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. outward p \<longrightarrow> ordered p"
    "\<forall> p. ordered p \<longrightarrow> attains p"
  shows "\<not> (\<exists> p. outward p \<and> \<not> attains p)"
  using assms by blast

lemma successful_outward_reception_belongs_to_spiritual_eating_while_outward_reception_alone_excludes_it:
  fixes outward spiritual :: "'p \<Rightarrow> bool"
    and successful signAlone :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. successful p \<longleftrightarrow> outward p \<and> spiritual p"
    "\<forall> p. signAlone p \<longleftrightarrow> outward p \<and> \<not> spiritual p"
  shows "(\<forall> p. successful p \<longrightarrow> spiritual p) \<and> (\<forall> p. signAlone p \<longrightarrow> \<not> successful p)"
  using assms by blast

lemma a_case_of_earlier_spiritual_eating_would_be_excluded_by_the_claim_that_such_eating_requires_the_instituted_rite:
  fixes father :: "'p"
    and outward spiritual :: "'p \<Rightarrow> bool"
  assumes "\<not> outward father"
    "\<forall> p. spiritual p \<longrightarrow> outward p"
  shows "\<not> spiritual father"
  using assms by blast

lemma spiritual_nourishment_of_a_person_desiring_reception_before_the_meal_supplies_one_witness_against_the_universal_necessity_claim:
  fixes candidate :: "'p"
    and desires incorporated nourished orally :: "'p \<Rightarrow> bool"
  assumes "desires candidate"
    "\<forall> p. desires p \<longrightarrow> incorporated p"
    "\<forall> p. incorporated p \<longrightarrow> nourished p"
    "\<not> orally candidate"
  shows "(incorporated candidate \<and> nourished candidate) \<and> \<not> (\<forall> p. nourished p \<longrightarrow> orally p)"
  by (rule incorporation_into_christ_by_desire_supplies_a_way_of_nourishment_that_corporeal_ingestion_does_not_model[where candidate=candidate and desires=desires and incorporated=incorporated and nourished=nourished and orally=orally, OF assms(1-4)])

lemma the_glosss_two_modes_make_room_for_both_directions_of_difference_between_outward_eating_and_its_spiritual_effect:
  fixes member unworthy :: "'p"
    and sacramental spiritual :: "'p \<Rightarrow> bool"
  assumes "spiritual member"
    "\<not> sacramental member"
    "sacramental unworthy"
    "\<not> spiritual unworthy"
  shows "\<not> (\<forall> p. spiritual p \<longrightarrow> sacramental p) \<and> \<not> (\<forall> p. sacramental p \<longrightarrow> spiritual p)"
  by (rule the_two_senses_of_eating_allow_the_apparent_contradiction_in_both_directions[where member=member and unworthy=unworthy and sacramental=sacramental and spiritual=spiritual, OF assms(1-4)])

lemma two_people_can_both_receive_the_rite_while_only_one_is_joined_to_christ_in_the_manner_signified:
  fixes first second :: "'p"
    and eats faith charity united :: "'p \<Rightarrow> bool"
  assumes "eats first \<and> eats second"
    "faith first \<and> charity first"
    "\<forall> p. united p \<longleftrightarrow> faith p \<and> charity p"
    "\<not> charity second"
  shows "(eats first \<and> united first) \<and> (eats second \<and> \<not> united second) \<and> first \<noteq> second"
  using assms by metis

lemma the_name_bread_of_angels_supports_angelic_nourishment_given_the_christological_reading_of_the_psalm:
  fixes angel :: "'a"
    and bread christ :: "'f"
    and nourishes :: "'f \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "nourishes bread angel"
    "bread = christ"
  shows "nourishes christ angel"
  using assms by blast

lemma the_shared_object_of_beatific_enjoyment_and_sacramental_reception_does_not_identify_their_respective_modes:
  fixes vision sign :: "'m"
    and christ :: "'g"
    and objectOf :: "'m \<Rightarrow> 'g"
    and orderedTo :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "objectOf vision = christ"
    "objectOf sign = christ"
    "orderedTo sign vision"
    "\<not> orderedTo vision sign"
  shows "objectOf sign = objectOf vision \<and> sign \<noteq> vision"
  using assms by metis

lemma including_angels_in_the_fellowship_denoted_by_the_meal_gives_the_objection_only_on_a_uniform_reading_of_participation:
  fixes angel :: "'p"
    and fellowship eats :: "'p \<Rightarrow> bool"
  assumes "fellowship angel"
    "\<forall> p. fellowship p \<longrightarrow> eats p"
  shows "eats angel"
  using assms by blast

lemma a_shared_fellowship_accessible_by_faith_or_by_vision_does_not_require_sacramental_signs_for_all_its_members:
  fixes pilgrim angel :: "'p"
    and member believes beholds usesSigns :: "'p \<Rightarrow> bool"
  assumes "member pilgrim \<and> member angel"
    "believes pilgrim"
    "\<forall> p. believes p \<longrightarrow> usesSigns p"
    "beholds angel"
    "\<forall> p. beholds p \<longrightarrow> \<not> usesSigns p"
  shows "(member pilgrim \<and> usesSigns pilgrim) \<and> (member angel \<and> \<not> usesSigns angel) \<and> \<not> (\<forall> p. member p \<longrightarrow> usesSigns p)"
  using assms by blast

lemma mutual_abiding_in_charity_applies_to_angels_under_the_johannine_description_of_spiritual_eating:
  fixes angel :: "'p"
    and abidesInChrist christAbides eats :: "'p \<Rightarrow> bool"
  assumes "abidesInChrist angel \<and> christAbides angel"
    "\<forall> p. abidesInChrist p \<longrightarrow> christAbides p \<longrightarrow> eats p"
  shows "eats angel"
  using assms by blast

lemma the_same_mutual_abiding_can_hold_in_two_persons_while_its_mode_differs_between_faith_and_open_vision:
  fixes pilgrim angel :: "'p"
    and faith vision :: "'m"
    and mode :: "'p \<Rightarrow> 'm"
    and united :: "'p \<Rightarrow> bool"
  assumes "united pilgrim \<and> united angel"
    "mode pilgrim = faith"
    "mode angel = vision"
    "faith \<noteq> vision"
  shows "\<not> (\<forall> p q. united p \<longrightarrow> united q \<longrightarrow> mode p = mode q)"
  using assms by metis

lemma augustines_exhortation_to_approach_the_altar_with_innocence_has_a_scope_that_excludes_angelic_communion_at_the_altar:
  fixes angel :: "'p"
    and comesToReceive eatsFromAltar :: "'p \<Rightarrow> bool"
  assumes "\<not> comesToReceive angel"
    "\<forall> p. eatsFromAltar p \<longrightarrow> comesToReceive p"
  shows "\<not> eatsFromAltar angel"
  using assms by blast

lemma the_angel_who_feeds_on_christ_by_vision_is_a_counterexample_to_requiring_a_sacramental_sign_of_every_spiritual_eater:
  fixes angel :: "'p"
    and vision feeds sign :: "'p \<Rightarrow> bool"
  assumes "vision angel"
    "\<forall> p. vision p \<longrightarrow> feeds p"
    "\<forall> p. vision p \<longrightarrow> \<not> sign p"
  shows "feeds angel \<and> \<not> (\<forall> p. feeds p \<longrightarrow> sign p)"
proof -
  have witness: "feeds angel \<and> \<not> sign angel"
    by (rule angelic_participation_in_christ_does_not_require_belief_under_sensible_signs[where angel=angel and beholdsChrist=vision and feedsOnChrist=feeds and needsSacramentalSigns=sign, OF assms(1-3)])
  from witness show ?thesis by blast
qed

end
