theory The_Speaker_The_Thanksgiving_And_The_Present_Indicative
  imports The_Subject_Of_Fraction_And_The_Identity_Of_The_Mixed_Wine
begin

lemma the_narrative_order_excludes_the_words_as_the_form_only_if_blessing_was_complete_before_their_utterance:
  fixes words blessing :: "'e"
    and laterThan realizes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "laterThan words blessing"
    "\<forall> x y. laterThan x y \<longrightarrow> \<not> realizes x y"
  shows "\<not> realizes words blessing"
  using assms by blast

lemma a_participle_attached_to_a_sequence_can_accompany_the_blessing_without_requiring_a_second_secret_utterance:
  fixes speech blessing giving :: "'e"
    and accompanies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and withinSeries :: "'e \<Rightarrow> bool"
  assumes "withinSeries blessing \<and> withinSeries giving"
    "\<forall> e. withinSeries e \<longrightarrow> accompanies speech e"
    "blessing \<noteq> giving"
  shows "(accompanies speech blessing \<and> accompanies speech giving) \<and> \<not> (\<forall> e. accompanies speech e \<longrightarrow> e = giving)"
  using assms by blast

lemma a_quotation_including_the_command_to_eat_proves_it_constitutive_only_if_the_whole_quotation_is_the_minimal_form:
  fixes command :: "'u"
    and quoted essential :: "'u \<Rightarrow> bool"
  assumes "quoted command"
    "\<forall> x. quoted x \<longrightarrow> essential x"
  shows "essential command"
  using assms by blast

lemma a_command_to_use_the_consecrated_gift_can_belong_to_its_second_perfection_while_presupposing_its_first:
  fixes command :: "'e"
    and ordersUse speaksOfGift requiredForConsecration :: "'e \<Rightarrow> bool"
  assumes "ordersUse command"
    "\<forall> x. ordersUse x \<longrightarrow> speaksOfGift x"
    "\<forall> x. ordersUse x \<longrightarrow> \<not> requiredForConsecration x"
  shows "speaksOfGift command \<and> \<not> (\<forall> x. speaksOfGift x \<longrightarrow> requiredForConsecration x)"
  using assms by blast

lemma the_baptismal_wording_imposes_an_explicit_ministerial_agent_only_if_all_sacramental_utterances_name_the_same_kind_of_act:
  fixes form :: "'u"
    and sacramental namesMinister :: "'u \<Rightarrow> bool"
  assumes "sacramental form"
    "\<forall> x. sacramental x \<longrightarrow> namesMinister x"
  shows "namesMinister form"
  using assms by blast

lemma the_presence_of_a_ministerial_act_of_application_in_baptism_distinguishes_it_from_the_conversion_signified_in_the_eucharist:
  fixes baptism eucharist :: "'r"
    and hasEssentialApplication :: "'r \<Rightarrow> bool"
  assumes "hasEssentialApplication baptism"
    "\<not> hasEssentialApplication eucharist"
  shows "baptism \<noteq> eucharist \<and> \<not> (\<forall> x y. hasEssentialApplication x \<longrightarrow> hasEssentialApplication y)"
  using assms by metis

lemma the_objection_about_an_isolated_utterance_requires_identifying_the_person_referred_to_with_the_minister_physically_speaking:
  fixes priest christ indicated :: "'p"
    and effectOn :: "'p \<Rightarrow> bool"
  assumes "indicated = priest"
    "priest \<noteq> christ"
    "\<forall> p. effectOn p \<longrightarrow> p = indicated"
  shows "\<not> effectOn christ"
  using assms by metis

lemma variation_in_the_surrounding_rites_can_coexist_with_a_common_form_and_with_an_obligation_to_observe_each_received_rite:
  fixes omitted :: "'r"
    and hasForm hasIntention respectsRite valid licit :: "'r \<Rightarrow> bool"
  assumes "hasForm omitted \<and> hasIntention omitted"
    "\<not> respectsRite omitted"
    "\<forall> x. hasForm x \<longrightarrow> hasIntention x \<longrightarrow> valid x"
    "\<forall> x. licit x \<longrightarrow> respectsRite x"
  shows "(valid omitted \<and> \<not> licit omitted) \<and> \<not> (\<forall> x. valid x \<longrightarrow> licit x)"
  using assms by blast

lemma ambroses_contrast_between_intercession_and_christs_words_distinguishes_parts_of_the_liturgy_with_different_functions:
  fixes institution intercession :: "'u"
    and inRite consecratory :: "'u \<Rightarrow> bool"
  assumes "consecratory institution"
    "inRite intercession"
    "\<not> consecratory intercession"
  shows "institution \<noteq> intercession \<and> \<not> (\<forall> x. inRite x \<longrightarrow> consecratory x)"
  by (rule a_prayer_in_the_liturgy_need_not_be_an_instituting_word_of_consecration[where institution=institution and intercession=intercession and partOfRite=inRite and consecratory=consecratory, OF assms(1-3)])

lemma the_one_who_utters_the_words_and_the_person_in_whose_name_they_are_uttered_can_differ:
  fixes saying :: "'u"
    and minister christ :: "'p"
    and voices speaksAs :: "'u \<Rightarrow> 'p"
    and possessive :: "'u \<Rightarrow> 'p"
  assumes "voices saying = minister"
    "speaksAs saying = christ"
    "\<forall> u. possessive u = speaksAs u"
    "minister \<noteq> christ"
  shows "(voices saying = minister \<and> possessive saying = christ) \<and> voices saying \<noteq> possessive saying"
  using assms by metis

lemma an_expression_of_becoming_would_be_preferable_if_the_intended_effect_were_a_change_still_in_progress:
  fixes becomes isWord :: "'w"
    and expressesProcess :: "'w \<Rightarrow> bool"
  assumes "expressesProcess becomes"
    "\<not> expressesProcess isWord"
  shows "becomes \<noteq> isWord \<and> \<not> (\<forall> w. w = isWord \<longrightarrow> expressesProcess w)"
  using assms by metis

lemma selecting_the_form_for_the_completed_effect_can_select_the_indicative_over_a_word_for_the_ongoing_process:
  fixes present process :: "'w"
    and expressesEnd fit :: "'w \<Rightarrow> bool"
  assumes "expressesEnd present \<and> \<not> expressesEnd process"
    "\<forall> w. fit w \<longleftrightarrow> expressesEnd w"
  shows "fit present \<and> \<not> fit process"
  using assms by blast

lemma the_imperative_of_creation_would_govern_the_rite_if_the_same_divine_word_required_the_same_grammatical_mood_in_every_action:
  fixes creation rite :: "'a"
    and mood :: "'a \<Rightarrow> 'm"
    and imperative :: "'m"
    and sameWord :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "sameWord creation rite"
    "mood creation = imperative"
    "\<forall> x y. sameWord x y \<longrightarrow> mood x = mood y"
  shows "mood rite = imperative"
  using assms by metis

lemma divine_efficacy_common_to_creation_and_consecration_need_not_impose_one_grammatical_mood:
  fixes creation rite :: "'a"
    and divine :: "'a \<Rightarrow> bool"
    and mood :: "'a \<Rightarrow> 'm"
    and imperative indicative :: "'m"
  assumes "divine creation \<and> divine rite"
    "mood creation = imperative \<and> mood rite = indicative"
    "imperative \<noteq> indicative"
  shows "\<not> (\<forall> x y. divine x \<longrightarrow> divine y \<longrightarrow> mood x = mood y)"
  using assms by metis

lemma equally_determinate_prior_and_final_terms_require_two_substantial_names_only_if_determinate_terms_are_signified_in_the_same_way:
  fixes bread body :: "'e"
    and determinate namedSubstantially :: "'e \<Rightarrow> bool"
  assumes "determinate bread \<and> determinate body"
    "namedSubstantially body"
    "\<forall> x y. determinate x \<longrightarrow> determinate y \<longrightarrow> namedSubstantially y \<longrightarrow> namedSubstantially x"
  shows "namedSubstantially bread"
  using assms by blast

lemma the_prior_term_and_the_final_term_can_be_equally_determinate_while_only_the_final_substance_remains:
  fixes bread body :: "'e"
    and determinate substantialAtEnd :: "'e \<Rightarrow> bool"
  assumes "determinate bread \<and> determinate body"
    "\<not> substantialAtEnd bread \<and> substantialAtEnd body"
  shows "(determinate bread \<and> determinate body) \<and> \<not> (\<forall> x y. determinate x \<longrightarrow> determinate y \<longrightarrow> (substantialAtEnd x \<longleftrightarrow> substantialAtEnd y))"
  using assms by blast

lemma requiring_a_proper_name_for_every_determinate_person_would_make_a_possessive_insufficient:
  fixes phrase :: "'w"
    and fixesPerson containsProperName :: "'w \<Rightarrow> bool"
  assumes "\<not> containsProperName phrase"
    "\<forall> w. fixesPerson w \<longrightarrow> containsProperName w"
  shows "\<not> fixesPerson phrase"
  using assms by blast

lemma the_first_person_possessive_can_identify_christ_by_the_person_represented_in_the_speaking:
  fixes saying :: "'u"
    and priest christ :: "'p"
    and voices represents possessive :: "'u \<Rightarrow> 'p"
  assumes "voices saying = priest"
    "represents saying = christ"
    "\<forall> u. possessive u = represents u"
    "priest \<noteq> christ"
  shows "(voices saying = priest \<and> possessive saying = christ) \<and> voices saying \<noteq> possessive saying"
  by (rule the_one_who_utters_the_words_and_the_person_in_whose_name_they_are_uttered_can_differ[where saying=saying and minister=priest and christ=christ and voices=voices and speaksAs=represents and possessive=possessive, OF assms(1-4)])

lemma the_conjunction_would_be_out_of_place_if_every_liturgical_word_in_the_formula_had_to_be_constitutive:
  fixes conjunction :: "'u"
    and inUse essential fitting :: "'u \<Rightarrow> bool"
  assumes "inUse conjunction"
    "\<not> essential conjunction"
    "\<forall> u. inUse u \<longrightarrow> fitting u \<longrightarrow> essential u"
  shows "\<not> fitting conjunction"
  using assms by blast

lemma a_conjunction_can_link_the_words_with_the_preceding_narrative_without_belonging_to_the_constitutive_form:
  fixes conjunction :: "'u"
    and connects usedInRite essential :: "'u \<Rightarrow> bool"
  assumes "connects conjunction"
    "\<forall> u. connects u \<longrightarrow> usedInRite u"
    "\<not> essential conjunction"
  shows "usedInRite conjunction \<and> \<not> (\<forall> u. usedInRite u \<longrightarrow> essential u)"
  using assms by blast

lemma matthews_report_supports_the_fittingness_of_the_formula_under_the_premise_that_christs_instituting_use_is_normative:
  fixes saying :: "'w"
    and usedInInstitution fitting :: "'w \<Rightarrow> bool"
  assumes "usedInInstitution saying"
    "\<forall> w. usedInInstitution w \<longrightarrow> fitting w"
  shows "\<exists> w. usedInInstitution w \<and> fitting w"
  using assms by blast

lemma orientation_to_a_finished_artifact_explains_why_a_form_can_represent_the_built_house_before_its_building_as_a_process:
  fixes house construction :: "'e"
    and intended representedFirst :: "'e \<Rightarrow> bool"
  assumes "intended house \<and> \<not> intended construction"
    "\<forall> x. representedFirst x \<longleftrightarrow> intended x"
  shows "representedFirst house \<and> \<not> representedFirst construction"
  using assms by blast

end
