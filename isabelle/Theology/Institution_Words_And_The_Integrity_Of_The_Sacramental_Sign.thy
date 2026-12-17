theory Institution_Words_And_The_Integrity_Of_The_Sacramental_Sign
  imports Lombard_Baptismal_Ministry_And_Confirmation_Arguments Signs_Of_Sanctification_And_The_Order_Of_Their_Objects
begin

lemma the_plurality_of_scriptural_metaphors_shows_that_a_common_referent_need_not_select_one_sensible_sign:
  fixes stone lion :: "'s"
    and god :: "'o"
    and signifies :: "'s \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "signifies stone god"
    "signifies lion god"
    "stone \<noteq> lion"
  shows "\<not> (\<forall> x y. signifies x god \<longrightarrow> signifies y god \<longrightarrow> x = y)"
  using assms by blast

lemma a_speaker_can_determine_one_sign_from_several_capable_of_signifying_the_same_thing:
  fixes water other :: "'s"
    and capable instituted :: "'s \<Rightarrow> bool"
  assumes "capable water \<and> capable other"
    "instituted water"
    "\<not> instituted other"
  shows "(\<exists> s. capable s \<and> instituted s) \<and> \<not> (\<forall> s. capable s \<longrightarrow> instituted s)"
  using assms by blast

lemma replacement_in_a_bodily_remedy_would_license_replacement_in_a_sacrament_only_if_the_relevant_powers_corresponded:
  fixes substitute :: "'s"
    and acceptedMedicine acceptedRite :: "'s \<Rightarrow> bool"
  assumes "acceptedMedicine substitute"
    "\<forall> s. acceptedMedicine s \<longrightarrow> acceptedRite s"
  shows "acceptedRite substitute"
  using assms by blast

lemma an_equal_natural_capacity_does_not_confer_an_equal_instituted_office:
  fixes water other :: "'s"
    and capacity :: "'s \<Rightarrow> 'n"
    and instituted :: "'s \<Rightarrow> bool"
  assumes "capacity water = capacity other"
    "instituted water"
    "\<not> instituted other"
  shows "\<not> (\<forall> a b. capacity a = capacity b \<longrightarrow> (instituted a \<longleftrightarrow> instituted b))"
  using assms by blast

lemma an_earlier_offering_determined_by_vow_would_settle_later_matter_only_if_the_order_of_worship_never_changed:
  fixes jacob newLaw :: "'t"
    and externallyFixed :: "'t \<Rightarrow> bool"
  assumes "\<not> externallyFixed jacob"
    "externallyFixed newLaw \<longrightarrow> externallyFixed jacob"
  shows "\<not> externallyFixed newLaw"
  using assms by blast

lemma the_transition_from_interior_direction_to_an_express_law_can_change_the_mode_of_determining_rites:
  fixes old newer :: "'t"
    and outwardLaw :: "'t \<Rightarrow> bool"
  assumes "\<not> outwardLaw old"
    "outwardLaw newer"
  shows "old \<noteq> newer \<and> \<not> (\<forall> a b. outwardLaw a \<longleftrightarrow> outwardLaw b)"
  using assms by metis

lemma water_is_named_in_johns_description_of_rebirth_in_the_spirit:
  fixes water :: "'e"
    and namedAsMatter sensible :: "'e \<Rightarrow> bool"
  assumes "namedAsMatter water"
    "sensible water"
  shows "\<exists> e. sensible e \<and> namedAsMatter e"
  using assms by blast

lemma calling_a_bodily_sign_a_visible_word_would_make_spoken_words_redundant_if_the_material_alone_already_determined_the_sense:
  fixes washing :: "'r"
    and visibleWord needsSpecification :: "'r \<Rightarrow> bool"
  assumes "visibleWord washing"
    "\<forall> r. visibleWord r \<longrightarrow> \<not> needsSpecification r"
  shows "\<not> needsSpecification washing"
  using assms by blast

lemma the_sensible_sign_of_water_can_leave_open_what_the_words_determine_about_its_use:
  fixes water :: "'s"
    and cleansing cooling :: "'o"
    and suggests specifies :: "'s \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "suggests water cleansing"
    "suggests water cooling"
    "specifies water cleansing"
    "cleansing \<noteq> cooling"
  shows "(\<exists> a b. suggests water a \<and> suggests water b \<and> a \<noteq> b) \<and> specifies water cleansing"
  by (rule words_can_specify_one_of_several_possible_meanings_of_one_material_sign[where water=water and cleansing=cleansing and cooling=cooling and suggests=suggests and specifies=specifies, OF assms(1-4)])

lemma the_natural_difference_between_physical_things_and_conventional_words_excludes_unity_only_under_a_one_genus_condition:
  fixes water speech :: "'s"
    and genusOf :: "'s \<Rightarrow> 'g"
    and combine :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "genusOf water \<noteq> genusOf speech"
    "\<forall> a b. combine a b \<longrightarrow> genusOf a = genusOf b"
  shows "\<not> combine water speech"
  using assms by blast

lemma two_naturally_different_terms_can_form_a_single_signifying_act_when_speech_determines_the_material_action:
  fixes act word :: "'e"
    and naturalKind :: "'e \<Rightarrow> 'n"
    and signifyingOffice :: "'e \<Rightarrow> 's"
  assumes "naturalKind act \<noteq> naturalKind word"
    "signifyingOffice act = signifyingOffice word"
  shows "signifyingOffice act = signifyingOffice word \<and> \<not> (\<forall> a b. signifyingOffice a = signifyingOffice b \<longrightarrow> naturalKind a = naturalKind b)"
  using assms by blast

lemma succession_to_older_rites_would_transfer_the_absence_of_a_prescribed_form_only_if_successors_had_identical_requirements:
  fixes old newer :: "'r"
    and fixedWords :: "'r \<Rightarrow> bool"
  assumes "\<not> fixedWords old"
    "fixedWords newer \<longrightarrow> fixedWords old"
  shows "\<not> fixedWords newer"
  using assms by blast

lemma the_blessing_in_numbers_and_profession_in_deuteronomy_show_verbal_worship_in_the_older_law:
  fixes blessing profession :: "'r"
    and earlier usesWords :: "'r \<Rightarrow> bool"
  assumes "earlier blessing \<and> usesWords blessing"
    "earlier profession \<and> usesWords profession"
    "blessing \<noteq> profession"
  shows "(\<exists> x y. x \<noteq> y \<and> earlier x \<and> usesWords x \<and> earlier y \<and> usesWords y) \<and> \<not> (\<forall> r. earlier r \<longrightarrow> \<not> usesWords r)"
  using assms by blast

lemma the_same_baptismal_water_with_and_without_the_word_does_not_have_the_same_sacramental_use:
  fixes spoken silent :: "'c"
    and water :: "'c \<Rightarrow> 'w"
    and washed words sacrament :: "'c \<Rightarrow> bool"
  assumes "water spoken = water silent"
    "washed spoken \<and> washed silent"
    "words spoken \<and> \<not> words silent"
    "\<forall> x. sacrament x \<longleftrightarrow> washed x \<and> words x"
  shows "sacrament spoken \<and> \<not> sacrament silent"
  by (rule conjunct1[OF the_same_water_can_be_used_in_a_sacramental_washing_and_in_one_without_the_prescribed_words[where spoken=spoken and silent=silent and liquid=water and washed=washed and words=words and sacrament=sacrament, OF assms(1-4)]])

lemma speech_sounds_differ_between_languages_even_where_the_salvation_sought_is_one:
  fixes latin greek :: "'u"
    and sound :: "'u \<Rightarrow> 's"
    and sought :: "'u \<Rightarrow> 'g"
  assumes "sound latin \<noteq> sound greek"
    "sought latin = sought greek"
  shows "\<not> (\<forall> a b. sought a = sought b \<longrightarrow> sound a = sound b)"
  using assms by blast

lemma translated_words_can_preserve_the_same_believed_sense_despite_different_sounds:
  fixes a b :: "'u"
    and sound :: "'u \<Rightarrow> 's"
    and meaning :: "'u \<Rightarrow> 'm"
    and required :: "'m"
    and acceptable :: "'u \<Rightarrow> bool"
  assumes "meaning a = required"
    "meaning b = required"
    "sound a \<noteq> sound b"
    "\<forall> u. meaning u = required \<longrightarrow> acceptable u"
  shows "(acceptable a \<and> acceptable b) \<and> \<not> (\<forall> x y. acceptable x \<longrightarrow> acceptable y \<longrightarrow> sound x = sound y)"
  using assms by blast

lemma synonymy_rules_out_uniqueness_of_the_sound_that_can_signify_a_given_meaning:
  fixes a b :: "'u"
    and meaning :: "'u \<Rightarrow> 'm"
  assumes "a \<noteq> b"
    "meaning a = meaning b"
  shows "\<not> (\<forall> x y. meaning x = meaning y \<longrightarrow> x = y)"
  using assms by blast

lemma the_ordinary_word_in_a_language_can_be_selected_from_several_words_with_the_same_meaning:
  fixes ordinary unusual :: "'u"
    and meaning :: "'u \<Rightarrow> 'm"
    and common :: "'u \<Rightarrow> bool"
  assumes "meaning ordinary = meaning unusual"
    "common ordinary"
    "\<not> common unusual"
  shows "meaning ordinary = meaning unusual \<and> \<not> (\<forall> x y. meaning x = meaning y \<longrightarrow> (common x \<longleftrightarrow> common y))"
  using assms by blast

lemma a_verbal_fault_in_an_acknowledged_rite_precludes_treating_every_imperfect_pronunciation_as_invalidating:
  fixes caseGiven :: "'r"
    and imperfect valid :: "'r \<Rightarrow> bool"
  assumes "imperfect caseGiven"
    "valid caseGiven"
  shows "\<not> (\<forall> r. imperfect r \<longrightarrow> \<not> valid r)"
  using assms by blast

lemma a_grammatical_fault_preserving_the_intended_sense_does_not_itself_establish_a_need_to_repeat_baptism:
  fixes priestCase :: "'r"
    and defective intendsChurch repeatNeeded :: "'r \<Rightarrow> bool"
  assumes "defective priestCase"
    "intendsChurch priestCase"
    "\<not> repeatNeeded priestCase"
  shows "(\<exists> r. defective r \<and> intendsChurch r) \<and> \<not> (\<forall> r. defective r \<longrightarrow> repeatNeeded r)"
  by (rule an_ignorant_grammatical_error_does_not_itself_require_rebaptism[where caseInLetter=priestCase and linguisticallyDefective=defective and intendsChurch=intendsChurch and requiresRepeat=repeatNeeded, OF assms(1-3)])

lemma the_two_matthean_passages_supply_definite_words_for_distinct_sacramental_actions:
  fixes eucharist baptism :: "'r"
    and hasWords :: "'r \<Rightarrow> bool"
  assumes "hasWords eucharist"
    "hasWords baptism"
    "eucharist \<noteq> baptism"
  shows "\<exists> r s. r \<noteq> s \<and> hasWords r \<and> hasWords s"
  using assms by blast

lemma the_prohibition_of_adding_to_scripture_would_exclude_every_change_to_a_formula_under_a_strict_transfer_of_the_textual_rule:
  fixes expression :: "'u"
    and adds prohibited :: "'u \<Rightarrow> bool"
  assumes "adds expression"
    "\<forall> u. adds u \<longrightarrow> prohibited u"
  shows "prohibited expression"
  using assms by blast

lemma an_explanatory_addition_and_a_false_claim_that_it_belongs_to_the_received_text_are_distinct:
  fixes explanation :: "'u"
    and expounds original :: "'u \<Rightarrow> bool"
  assumes "expounds explanation"
    "\<not> original explanation"
  shows "\<not> (\<forall> u. expounds u \<longrightarrow> original u)"
  using assms by blast

lemma a_change_in_word_count_would_change_sacramental_species_if_species_were_fixed_by_number_of_words:
  fixes short longer :: "'u"
    and wordCount :: "'u \<Rightarrow> nat"
    and sameSpecies :: "'u \<Rightarrow> 'u \<Rightarrow> bool"
  assumes "wordCount short \<noteq> wordCount longer"
    "\<forall> x y. sameSpecies x y \<longrightarrow> wordCount x = wordCount y"
  shows "\<not> sameSpecies short longer"
  using assms by blast

lemma where_signified_meaning_determines_the_form_a_semantic_change_can_matter_even_when_a_merely_verbal_change_does_not:
  fixes base gloss altered :: "'u"
    and meaning :: "'u \<Rightarrow> 'm"
    and sameSpecies :: "'u \<Rightarrow> 'u \<Rightarrow> bool"
  assumes "meaning base = meaning gloss"
    "meaning base \<noteq> meaning altered"
    "\<forall> x y. meaning x = meaning y \<longrightarrow> sameSpecies x y"
    "\<forall> x y. sameSpecies x y \<longrightarrow> meaning x = meaning y"
  shows "sameSpecies base gloss \<and> \<not> sameSpecies base altered"
proof -
  have difference: "\<not> sameSpecies base altered" by (rule if_words_determine_the_species_a_change_of_that_determination_changes_the_rite[where first=base and second=altered and signification=meaning and sameSacramentalSpecies=sameSpecies, OF assms(2,4)])
  from assms(1,3) difference show ?thesis by blast
qed

lemma licensing_any_verbal_variation_would_license_even_a_change_of_order_destroying_the_meaning:
  fixes disrupted :: "'u"
    and varies allowed :: "'u \<Rightarrow> bool"
  assumes "varies disrupted"
    "\<forall> u. varies u \<longrightarrow> allowed u"
  shows "allowed disrupted"
  using assms by blast

lemma the_semantic_and_intentional_tests_distinguish_a_small_pause_from_an_interruption_destroying_the_utterance:
  fixes small broken :: "'u"
    and preserves intends allowed :: "'u \<Rightarrow> bool"
  assumes "preserves small \<and> intends small"
    "\<not> preserves broken"
    "\<forall> u. preserves u \<longrightarrow> intends u \<longrightarrow> allowed u"
    "\<forall> u. allowed u \<longrightarrow> preserves u"
  shows "allowed small \<and> \<not> allowed broken"
  by (rule a_verbal_change_preserving_intended_meaning_differs_from_a_substantial_change[where incidental=small and substantial=broken and preservesMeaning=preserves and aimsAtChurchRite=intends and validChange=allowed, OF assms(1-4)])

lemma the_latin_and_greek_baptismal_expressions_supply_distinct_formulations_of_an_accepted_rite:
  fixes latin greek :: "'r"
    and formOf :: "'r \<Rightarrow> 'u"
    and valid :: "'r \<Rightarrow> bool"
  assumes "valid latin"
    "valid greek"
    "formOf latin \<noteq> formOf greek"
  shows "\<not> (\<forall> x y. valid x \<longrightarrow> valid y \<longrightarrow> formOf x = formOf y)"
  using assms by blast

end
