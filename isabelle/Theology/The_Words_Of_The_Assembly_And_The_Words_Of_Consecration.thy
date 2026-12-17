theory The_Words_Of_The_Assembly_And_The_Words_Of_Consecration
  imports Sacred_Places_The_Suitability_Of_Materials_And_The_Form_Of_The_Rite
begin

lemma ambroses_exclusive_claim_for_the_words_that_consecrate_only_excludes_other_liturgical_words_if_the_rite_contains_nothing_besides_consecration:
  fixes prayer :: "'w"
    and wordsOfChrist consecratory belongs :: "'w \<Rightarrow> bool"
  assumes "\<not> wordsOfChrist prayer"
    "\<forall> w. consecratory w \<longrightarrow> wordsOfChrist w"
    "\<forall> w. belongs w \<longrightarrow> consecratory w"
  shows "\<not> belongs prayer"
  using assms by blast

lemma a_preparatory_prayer_can_belong_to_the_celebration_without_belonging_to_its_consecrating_words:
  fixes prayer :: "'w"
    and prepares belongs consecratory :: "'w \<Rightarrow> bool"
  assumes "prepares prayer"
    "\<forall> w. prepares w \<longrightarrow> belongs w"
    "\<not> consecratory prayer"
  shows "(belongs prayer \<and> \<not> consecratory prayer) \<and> \<not> (\<forall> w. belongs w \<longrightarrow> consecratory w)"
  using assms by blast

lemma an_unreported_gesture_would_be_excluded_from_the_liturgical_narrative_if_the_gospels_were_an_exhaustive_record:
  fixes eyesRaised :: "'g"
    and written occurred fittingToReport :: "'g \<Rightarrow> bool"
  assumes "\<not> written eyesRaised"
    "\<forall> g. occurred g \<longrightarrow> written g"
    "\<forall> g. fittingToReport g \<longrightarrow> occurred g"
  shows "\<not> fittingToReport eyesRaised"
  using assms by blast

lemma the_received_account_of_the_raised_eyes_can_be_warranted_under_the_tradition_premise_even_without_an_express_gospel_report_of_the_supper_gesture:
  fixes gesture :: "'g"
    and used received written warranted :: "'g \<Rightarrow> bool"
  assumes "used gesture"
    "received gesture"
    "\<not> written gesture"
    "\<forall> g. used g \<longrightarrow> received g \<longrightarrow> warranted g"
  shows "(warranted gesture \<and> \<not> written gesture) \<and> \<not> (\<forall> g. warranted g \<longrightarrow> written g)"
proof -
  have h: "warranted gesture" by (rule the_churchs_received_liturgical_use_supports_the_formula_given_the_articles_premise_of_apostolic_instruction[where formula=gesture and used=used and taughtByApostles=received and fitting=warranted, OF assms(1,2,4)])
  from h assms(3) show ?thesis by blast
qed

lemma the_other_sacraments_would_fix_the_same_rule_for_common_intercession_if_shared_destination_fixed_every_liturgical_element:
  fixes other eucharist :: "'r"
    and orderedToSalvation intercedesForAll :: "'r \<Rightarrow> bool"
  assumes "orderedToSalvation other \<and> orderedToSalvation eucharist"
    "\<not> intercedesForAll other"
    "\<forall> a b. orderedToSalvation a \<longrightarrow> orderedToSalvation b \<longrightarrow> (intercedesForAll a \<longleftrightarrow> intercedesForAll b)"
  shows "\<not> intercedesForAll eucharist"
  using assms by blast

lemma the_common_intercession_can_extend_to_one_for_whom_the_offering_is_made_who_is_absent_from_communion:
  fixes present absent :: "'p"
    and receives offeredFor :: "'p \<Rightarrow> bool"
  assumes "receives present"
    "offeredFor present"
    "offeredFor absent \<and> \<not> receives absent"
  shows "(\<exists> p. receives p \<and> offeredFor p) \<and> \<not> (\<forall> p. offeredFor p \<longrightarrow> receives p)"
  by (rule persons_for_whom_the_rite_is_offered_can_include_a_person_other_than_those_now_receiving[where recipient=present and absent=absent and receives=receives and offeredFor=offeredFor, OF assms(1-3)])

lemma baptisms_title_as_sacrament_of_faith_would_exclude_eucharistic_instruction_if_all_instruction_belonged_exclusively_to_initiation:
  fixes assembly :: "'a"
    and alreadyInitiated needsInitiation fitsInstruction :: "'a \<Rightarrow> bool"
  assumes "alreadyInitiated assembly"
    "\<forall> a. alreadyInitiated a \<longrightarrow> \<not> needsInitiation a"
    "\<forall> a. fitsInstruction a \<longrightarrow> needsInitiation a"
  shows "\<not> fitsInstruction assembly"
  using assms by blast

lemma a_catechumen_can_share_in_hearing_instruction_before_being_admitted_to_eucharistic_communion:
  fixes catechumen :: "'p"
    and mayHear instructed mayReceive initiated :: "'p \<Rightarrow> bool"
  assumes "mayHear catechumen"
    "\<forall> p. mayHear p \<longrightarrow> instructed p"
    "\<not> initiated catechumen"
    "\<forall> p. mayReceive p \<longrightarrow> initiated p"
  shows "(instructed catechumen \<and> \<not> mayReceive catechumen) \<and> \<not> (\<forall> p. mayHear p \<longrightarrow> mayReceive p)"
  using assms by blast

lemma requiring_devotion_in_each_sacrament_would_require_the_same_admonition_only_if_that_common_condition_fixed_the_mode_of_preparation:
  fixes first second :: "'r"
    and requiresDevotion usesPreface :: "'r \<Rightarrow> bool"
  assumes "requiresDevotion first \<and> requiresDevotion second"
    "usesPreface first \<and> \<not> usesPreface second"
  shows "\<not> (\<forall> a b. requiresDevotion a \<longrightarrow> requiresDevotion b \<longrightarrow> (usesPreface a \<longleftrightarrow> usesPreface b))"
  using assms by blast

lemma cyprians_public_response_reminds_the_whole_people_to_direct_attention_to_god_without_guaranteeing_what_is_in_each_heart:
  fixes distracted :: "'p"
    and answers summoned attentive :: "'p \<Rightarrow> bool"
  assumes "answers distracted"
    "\<forall> p. answers p \<longrightarrow> summoned p"
    "\<not> attentive distracted"
  shows "(summoned distracted \<and> \<not> attentive distracted) \<and> \<not> (\<forall> p. answers p \<longrightarrow> attentive p)"
  using assms by blast

lemma the_priests_sole_power_of_consecration_would_make_him_the_sole_speaker_only_if_every_utterance_were_a_priestly_consecratory_act:
  fixes chant :: "'w"
    and liturgical reservedToPriest spokenByPriest :: "'w \<Rightarrow> bool"
  assumes "liturgical chant"
    "\<forall> w. liturgical w \<longrightarrow> reservedToPriest w"
    "\<forall> w. reservedToPriest w \<longrightarrow> spokenByPriest w"
  shows "spokenByPriest chant"
  using assms by blast

lemma the_priest_can_begin_a_profession_that_the_people_complete_while_his_own_offering_has_a_different_distribution_of_speakers:
  fixes creed offering :: "'w"
    and priestBegins peopleContinue priestAlone :: "'w \<Rightarrow> bool"
  assumes "priestBegins creed"
    "peopleContinue creed"
    "priestAlone offering"
    "\<forall> w. priestAlone w \<longrightarrow> \<not> peopleContinue w"
  shows "(priestBegins creed \<and> peopleContinue creed) \<and> \<not> peopleContinue offering \<and> creed \<noteq> offering"
  using assms by metis

lemma asking_for_a_certain_effect_would_be_superfluous_only_if_a_petition_required_uncertainty_about_that_very_effect:
  fixes effect :: "'e"
    and certain appropriatePetition :: "'e \<Rightarrow> bool"
  assumes "certain effect"
    "\<forall> e. appropriatePetition e \<longrightarrow> \<not> certain e"
  shows "\<not> appropriatePetition effect"
  using assms by blast

lemma certainty_about_consecration_and_petition_for_its_fruit_can_stand_together_when_the_words_for_us_restrict_the_request:
  fixes change benefit :: "'e"
    and certain soughtAsFruit :: "'e \<Rightarrow> bool"
  assumes "certain change"
    "soughtAsFruit benefit"
    "\<not> soughtAsFruit change"
  shows "(certain change \<and> soughtAsFruit benefit) \<and> benefit \<noteq> change \<and> \<not> (\<forall> e. certain e \<longrightarrow> soughtAsFruit e)"
  using assms by metis

lemma a_request_for_comparison_with_the_older_sacrifices_seems_inappropriate_if_it_compares_the_intrinsic_excellence_of_the_gifts:
  fixes new ancient :: "'r"
    and moreExcellent :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and asksForEqualWorth :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "moreExcellent new ancient"
    "\<forall> x y. asksForEqualWorth x y \<longrightarrow> \<not> moreExcellent x y"
  shows "\<not> asksForEqualWorth new ancient"
  using assms by blast

lemma the_ancient_offerers_devotion_can_be_the_standard_of_petition_despite_inequality_in_the_intrinsic_worth_of_the_offerings:
  fixes later earlier :: "'r"
    and intrinsicallyHigher :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and offeredDevoutly acceptableOnThatGround :: "'r \<Rightarrow> bool"
  assumes "intrinsicallyHigher later earlier"
    "offeredDevoutly earlier"
    "offeredDevoutly later"
    "\<forall> r. offeredDevoutly r \<longrightarrow> acceptableOnThatGround r"
    "\<forall> r. \<not> intrinsicallyHigher r r"
  shows "(acceptableOnThatGround earlier \<and> acceptableOnThatGround later) \<and> later \<noteq> earlier"
  using assms by metis

lemma the_supplication_to_carry_these_things_heavenward_is_incompatible_with_the_account_of_presence_if_it_demands_local_transport_of_the_body:
  fixes body :: "'o"
    and transported literalPetition :: "'o \<Rightarrow> bool"
  assumes "\<not> transported body"
    "\<forall> x. literalPetition x \<longrightarrow> transported x"
  shows "\<not> literalPetition body"
  using assms by blast

lemma presentation_of_the_peoples_petitions_and_union_of_the_mystical_body_give_the_angelic_language_a_subject_other_than_transport_of_the_species:
  fixes assisting christological :: "'r"
    and presentsPetitions joinsMembers fulfillsRequest transportsSpecies :: "'r \<Rightarrow> bool"
  assumes "presentsPetitions assisting"
    "joinsMembers christological"
    "\<forall> r. presentsPetitions r \<longrightarrow> fulfillsRequest r"
    "\<forall> r. joinsMembers r \<longrightarrow> fulfillsRequest r"
    "\<not> transportsSpecies assisting"
  shows "(fulfillsRequest assisting \<and> fulfillsRequest christological) \<and> \<not> (\<forall> r. fulfillsRequest r \<longrightarrow> transportsSpecies r)"
  using assms by blast

lemma appeal_to_james_and_basil_can_warrant_a_written_liturgy_with_more_words_than_the_consecrating_formula:
  fixes rite :: "'r"
    and transmitted approved manyWords allowed :: "'r \<Rightarrow> bool"
  assumes "transmitted rite"
    "approved rite"
    "manyWords rite"
    "\<forall> r. transmitted r \<longrightarrow> approved r \<longrightarrow> allowed r"
  shows "(allowed rite \<and> manyWords rite) \<and> \<not> (\<forall> r. allowed r \<longrightarrow> \<not> manyWords r)"
  using assms by blast

lemma preparation_instruction_oblation_consecration_communion_and_thanksgiving_follow_one_order_with_different_purposes:
  fixes preparation instruction oblation consecration reception thanksgiving :: "nat"
  assumes "preparation < instruction"
    "instruction < oblation"
    "oblation < consecration"
    "consecration < reception"
    "reception < thanksgiving"
  shows "(preparation < oblation \<and> instruction < thanksgiving) \<and> oblation < reception \<and> consecration < thanksgiving"
proof -
  have afterOffering: "oblation < reception" using assms(3,4) by (rule less_trans)
  have beforeThanks: "consecration < thanksgiving" using assms(4,5) by (rule less_trans)
  have final: "oblation < thanksgiving" using assms(3) beforeThanks by (rule less_trans)
  have outer: "preparation < oblation \<and> instruction < thanksgiving" by (rule preparation_and_instruction_precede_the_celebration_in_the_order_of_the_rite[where preparation=preparation and instruction=instruction and celebration=oblation and thanksgiving=thanksgiving, OF assms(1,2) final])
  show ?thesis by (rule conjI[OF outer conjI[OF afterOffering beforeThanks]])
qed

end
