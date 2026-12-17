theory Preparations_For_Worship_And_The_Changing_Reference_Of_Figures
  imports Moral_Ceremonies Further_Moral_Precepts_And_The_Meanings_Of_Justification
begin

lemma the_food_and_clothing_rules_would_disprove_a_worship_definition_if_the_indirect_preparation_of_worshippers_were_excluded:
  fixes garment :: "'p"
    and moral judicial ceremonial directsToCult :: "'p \<Rightarrow> bool"
  assumes "moral garment \<or> judicial garment \<or> ceremonial garment"
    "\<not> moral garment \<and> \<not> judicial garment"
    "\<not> directsToCult garment"
  shows "ceremonial garment \<and> \<not> (\<forall> p. ceremonial p \<longrightarrow> directsToCult p)"
  using assms by blast

lemma clothing_or_food_can_be_ordered_to_worship_through_the_fitness_of_the_worshipper_without_being_an_offering:
  fixes garment offering :: "'p"
    and preparesFit immediate relatedToCult ceremonial :: "'p \<Rightarrow> bool"
  assumes "preparesFit garment \<and> \<not> immediate garment"
    "immediate offering"
    "\<forall> p. preparesFit p \<longrightarrow> relatedToCult p"
    "\<forall> p. relatedToCult p \<longrightarrow> ceremonial p"
  shows "(relatedToCult garment \<and> ceremonial garment \<and> \<not> immediate garment) \<and> garment \<noteq> offering"
  using assms by metis

lemma the_proposed_derivation_from_festal_candles_would_exclude_other_acts_of_worship_if_it_fixed_the_extension_of_ceremony:
  fixes ordinaryRite :: "'p"
    and belongsToWorship festal ceremonial :: "'p \<Rightarrow> bool"
  assumes "belongsToWorship ordinaryRite \<and> \<not> festal ordinaryRite"
    "\<forall> p. ceremonial p \<longrightarrow> festal p"
  shows "(belongsToWorship ordinaryRite \<and> \<not> ceremonial ordinaryRite) \<and> \<not> (\<forall> p. belongsToWorship p \<longrightarrow> ceremonial p)"
  using assms by blast

lemma the_olive_oil_lamp_in_leviticus_does_not_establish_that_the_cultic_lights_were_wax_candles:
  fixes lamp :: "'l"
    and cultLight oilLamp waxCandle :: "'l \<Rightarrow> bool"
  assumes "cultLight lamp \<and> oilLamp lamp"
    "\<forall> l. oilLamp l \<longrightarrow> \<not> waxCandle l"
  shows "(cultLight lamp \<and> \<not> waxCandle lamp) \<and> \<not> (\<forall> l. cultLight l \<longrightarrow> waxCandle l)"
  using assms by blast

lemma taking_every_rule_of_salvation_as_ceremonial_would_include_commands_beyond_the_cult:
  fixes judicial :: "'p"
    and salutary ceremonial directsWorship :: "'p \<Rightarrow> bool"
  assumes "salutary judicial \<and> \<not> directsWorship judicial"
    "\<forall> p. salutary p \<longrightarrow> ceremonial p"
  shows "ceremonial judicial \<and> \<not> (\<forall> p. ceremonial p \<longrightarrow> directsWorship p)"
  using assms by blast

lemma the_christian_claim_that_salvation_is_from_god_can_explain_an_emphatic_use_of_rule_of_salvation_without_turning_it_into_a_greek_etymology:
  fixes cult civil :: "'p"
    and orderedToGod promotesSalvation speciallySoCalled :: "'p \<Rightarrow> bool"
  assumes "promotesSalvation cult \<and> promotesSalvation civil"
    "orderedToGod cult \<and> \<not> orderedToGod civil"
    "\<forall> p. orderedToGod p \<longrightarrow> speciallySoCalled p"
  shows "(promotesSalvation cult \<and> speciallySoCalled cult) \<and> (promotesSalvation civil \<and> \<not> orderedToGod civil) \<and> cult \<noteq> civil"
  using assms by metis

lemma known_reasons_for_passover_and_the_sabbath_challenge_identification_of_worship_with_ordinances_whose_reason_is_unmanifest:
  fixes passover sabbath :: "'p"
    and servesCult statedReason ceremonial :: "'p \<Rightarrow> bool"
  assumes "servesCult passover \<and> servesCult sabbath"
    "statedReason passover \<and> statedReason sabbath"
    "\<forall> p. ceremonial p \<longrightarrow> \<not> statedReason p"
  shows "(\<not> ceremonial passover \<and> \<not> ceremonial sabbath) \<and> \<not> (\<forall> p. servesCult p \<longrightarrow> ceremonial p)"
  using assms by blast

lemma the_obscurity_of_a_figurative_rationale_can_coexist_with_a_disclosed_reason_for_a_rite_and_does_not_define_its_relation_to_worship:
  fixes feast :: "'p"
    and servesWorship historicalExplained figuralDepth notFullyManifest :: "'p \<Rightarrow> bool"
  assumes "servesWorship feast"
    "historicalExplained feast"
    "figuralDepth feast"
    "\<forall> p. figuralDepth p \<longrightarrow> notFullyManifest p"
  shows "(servesWorship feast \<and> historicalExplained feast \<and> notFullyManifest feast) \<and> \<not> (\<forall> p. notFullyManifest p \<longrightarrow> \<not> historicalExplained p)"
  using assms by blast

lemma jethros_two_instructions_join_mosess_representative_office_before_god_to_his_teaching_of_the_rites:
  fixes moses :: "'p"
    and rite :: "'r"
    and standsBeforeGod :: "'p \<Rightarrow> bool"
    and mustTeach chargedToPresent :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and revealedPractice :: "'r \<Rightarrow> bool"
  assumes "standsBeforeGod moses \<and> mustTeach moses rite"
    "revealedPractice rite"
    "\<forall> p r. mustTeach p r \<longrightarrow> revealedPractice r \<longrightarrow> chargedToPresent p r"
  shows "\<exists> p. standsBeforeGod p \<and> chargedToPresent p rite"
  using assms by blast

lemma specifying_a_mode_of_worship_can_give_a_rule_a_ceremonial_character_even_though_the_mode_is_not_deducible_from_the_general_natural_duty:
  fixes rite :: "'p"
    and determines derived deduced externalAct ceremonial directsWorship :: "'p \<Rightarrow> bool"
  assumes "determines rite"
    "\<forall> p. determines p \<longrightarrow> derived p"
    "\<not> deduced rite"
    "\<forall> p. determines p \<longrightarrow> externalAct p"
    "\<forall> p. determines p \<longrightarrow> externalAct p \<longrightarrow> ceremonial p"
    "\<forall> p. ceremonial p \<longrightarrow> directsWorship p"
  shows "(ceremonial rite \<and> directsWorship rite) \<and> (derived rite \<and> \<not> deduced rite)"
proof -
  note earlier = a_ceremonial_determination_can_particularize_worship_while_the_natural_duty_to_worship_remains_moral[where offering=rite and determines=determines and derived=derived and deduced=deduced and outward=externalAct and ceremonial=ceremonial, OF assms(1-5)]
  from earlier assms(6) show ?thesis by blast
qed

lemma the_duty_of_the_teacher_to_be_understood_rules_out_an_unexplained_figure_only_if_no_learner_can_receive_anything_through_it:
  fixes figure :: "'p"
    and explicitlyExplained intelligible fittingInstruction :: "'p \<Rightarrow> bool"
  assumes "\<not> explicitlyExplained figure"
    "\<forall> p. intelligible p \<longrightarrow> explicitlyExplained p"
    "\<forall> p. fittingInstruction p \<longrightarrow> intelligible p"
  shows "\<not> fittingInstruction figure"
  using assms by blast

lemma implicit_knowledge_in_the_observance_of_a_figure_can_be_within_capacity_when_a_full_exposition_would_exceed_it:
  fixes worshipper :: "'p"
    and observes knowsImplicitly canGraspFully taughtFully :: "'p \<Rightarrow> bool"
  assumes "observes worshipper"
    "\<not> canGraspFully worshipper"
    "\<forall> p. observes p \<longrightarrow> knowsImplicitly p"
    "\<forall> p. taughtFully p \<longrightarrow> canGraspFully p"
  shows "(knowsImplicitly worshipper \<and> \<not> taughtFully worshipper) \<and> \<not> (\<forall> p. knowsImplicitly p \<longrightarrow> canGraspFully p)"
  using assms by blast

lemma the_theatrical_objection_requires_the_representative_feature_of_a_performance_to_exhaust_its_moral_description:
  fixes rite :: "'a"
    and represents theatrical fittingCult :: "'a \<Rightarrow> bool"
  assumes "represents rite"
    "\<forall> a. represents a \<longrightarrow> theatrical a"
    "\<forall> a. theatrical a \<longrightarrow> \<not> fittingCult a"
  shows "\<not> fittingCult rite"
  using assms by blast

lemma two_uses_of_sensible_representation_can_address_different_limits_in_what_reason_grasps:
  fixes poetry divine :: "'o"
    and deficient exceeds usesFigure :: "'o \<Rightarrow> bool"
  assumes "deficient poetry"
    "exceeds divine \<and> \<not> deficient divine"
    "\<forall> obj. deficient obj \<longrightarrow> usesFigure obj"
    "\<forall> obj. exceeds obj \<longrightarrow> usesFigure obj"
  shows "(usesFigure poetry \<and> usesFigure divine) \<and> poetry \<noteq> divine \<and> \<not> (\<forall> obj. usesFigure obj \<longrightarrow> deficient obj)"
  using assms by metis

lemma the_primacy_of_faith_hope_and_charity_excludes_outward_figures_only_if_every_act_ordered_to_worship_is_one_of_the_inward_acts:
  fixes rite :: "'a"
    and worship inward figures :: "'a \<Rightarrow> bool"
  assumes "worship rite"
    "\<forall> a. worship a \<longrightarrow> inward a"
    "\<forall> a. inward a \<longrightarrow> \<not> figures a"
  shows "\<not> figures rite"
  using assms by blast

lemma an_exterior_rite_can_be_ordered_to_the_inward_worship_of_faith_hope_and_charity_without_being_identical_to_it:
  fixes rite inwardAct :: "'a"
    and orderedTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and figurative :: "'a \<Rightarrow> bool"
  assumes "orderedTo rite inwardAct"
    "figurative rite"
    "\<not> figurative inwardAct"
  shows "(orderedTo rite inwardAct \<and> rite \<noteq> inwardAct) \<and> \<not> (\<forall> a b. orderedTo a b \<longrightarrow> \<not> figurative b \<longrightarrow> \<not> figurative a)"
  using assms by metis

lemma the_demand_for_worship_in_spirit_and_truth_excludes_figures_only_if_a_figure_of_truth_is_incompatible_with_true_worship:
  fixes rite :: "'a"
    and fitting trueWorship figurative :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fitting a \<longrightarrow> trueWorship a"
    "\<forall> a. figurative a \<longrightarrow> \<not> trueWorship a"
    "figurative rite"
  shows "\<not> fitting rite"
  using assms by blast

lemma fuller_access_to_interior_worship_through_christ_can_change_the_content_of_a_figure_while_glory_is_still_awaited:
  fixes way glory :: "'e"
    and madeManifest awaited :: "'e \<Rightarrow> bool"
  assumes "madeManifest way"
    "awaited glory"
    "\<forall> e. awaited e \<longrightarrow> \<not> madeManifest e"
  shows "(madeManifest way \<and> \<not> madeManifest glory) \<and> way \<noteq> glory"
  using assms by metis

lemma pauls_shadow_of_things_to_come_includes_food_festivals_and_sabbaths_in_a_common_prospective_relation:
  fixes food sabbath :: "'r"
    and shadow futureReference :: "'r \<Rightarrow> bool"
  assumes "shadow food \<and> shadow sabbath"
    "\<forall> r. shadow r \<longrightarrow> futureReference r"
    "food \<noteq> sabbath"
  shows "\<exists> a b. a \<noteq> b \<and> futureReference a \<and> futureReference b"
  using assms by blast

lemma the_fulfilled_way_and_the_still_awaited_end_distinguish_christian_commemoration_from_twofold_mosaic_anticipation:
  fixes oldRite newRite :: "'r"
    and future past :: "'t"
    and referenceToChrist referenceToGlory :: "'r \<Rightarrow> 't"
  assumes "referenceToChrist oldRite = future"
    "referenceToChrist newRite = past"
    "future \<noteq> past"
    "referenceToGlory oldRite = future \<and> referenceToGlory newRite = future"
  shows "oldRite \<noteq> newRite \<and> referenceToGlory oldRite = referenceToGlory newRite \<and> \<not> (\<forall> r. referenceToGlory r = future \<longrightarrow> referenceToChrist r = future)"
proof -
  note different = the_figure_changes_as_the_signified_event_is_fulfilled[where refersTo=referenceToChrist and prediction=oldRite and commemoration=newRite and future=future and past=past, OF assms(1-3)]
  from different assms(2-4) show ?thesis by metis
qed

end
