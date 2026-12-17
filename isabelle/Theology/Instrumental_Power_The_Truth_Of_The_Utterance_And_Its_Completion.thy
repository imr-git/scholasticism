theory Instrumental_Power_The_Truth_Of_The_Utterance_And_Its_Completion
  imports The_Chalice_The_Covenant_And_Its_Witnesses
begin

lemma the_damascene_attribution_to_the_spirit_alone_excludes_created_instruments_only_if_alone_rules_out_every_subordinate_cause:
  fixes spirit words :: "'a"
    and effects :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. effects a \<longrightarrow> a = spirit"
    "words \<noteq> spirit"
  shows "\<not> effects words"
  using assms by blast

lemma sole_principal_causality_is_consistent_with_taking_part_as_a_dependent_instrument:
  fixes words god :: "'a"
    and actsThrough :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and sufficientInItself contributes :: "'a \<Rightarrow> bool"
  assumes "actsThrough words god"
    "sufficientInItself god"
    "\<forall> x y. actsThrough x y \<longrightarrow> sufficientInItself y \<longrightarrow> contributes x"
    "\<not> sufficientInItself words"
  shows "contributes words \<and> \<not> (\<forall> a. contributes a \<longrightarrow> sufficientInItself a)"
  by (rule an_instrument_disposing_matter_for_substantial_change_can_share_in_a_principals_power_that_exceeds_its_own[where quality=words and principal=god and actsThrough=actsThrough and ableInOwnRight=sufficientInItself and contributes=contributes, OF assms(1-4)])

lemma the_comparison_with_creation_rules_out_created_contribution_only_if_all_miracles_have_the_same_exclusion_of_instruments:
  fixes creation consecration :: "'e"
    and miraculous usesCreatedInstrument :: "'e \<Rightarrow> bool"
  assumes "miraculous creation \<and> miraculous consecration"
    "\<not> usesCreatedInstrument creation"
    "\<forall> x y. miraculous x \<longrightarrow> miraculous y \<longrightarrow> (usesCreatedInstrument x \<longleftrightarrow> usesCreatedInstrument y)"
  shows "\<not> usesCreatedInstrument consecration"
  using assms by blast

lemma the_exclusion_of_a_material_instrument_from_creation_depends_on_a_condition_absent_from_eucharistic_conversion:
  fixes god :: "'a"
    and creates principal instrument :: "'a \<Rightarrow> bool"
    and uses :: "'a \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "\<forall> a. creates a \<longrightarrow> principal a \<or> instrument a"
    "\<forall> a. principal a \<longrightarrow> creates a \<longrightarrow> a = god"
    "\<forall> a. instrument a \<longrightarrow> (\<exists> m. uses a m)"
    "\<forall> a m. creates a \<longrightarrow> \<not> uses a m"
  shows "\<forall> a. creates a \<longrightarrow> a = god"
  by (rule creation_excludes_an_independently_creating_instrument[where god=god and creates=creates and principal=principal and instrumental=instrument and usesSubstrate=uses, OF assms(1-4)])

lemma successive_sound_would_exclude_an_instantaneous_effect_if_the_effect_had_to_be_extended_over_the_same_interval:
  fixes words :: "'e"
    and temporallyExtended effectsAtOnce :: "'e \<Rightarrow> bool"
  assumes "temporallyExtended words"
    "\<forall> e. temporallyExtended e \<longrightarrow> \<not> effectsAtOnce e"
  shows "\<not> effectsAtOnce words"
  using assms by blast

lemma completion_of_one_meaning_at_the_last_word_can_fix_one_instant_of_efficacy_for_a_successive_utterance:
  fixes early finish :: "'t"
    and meaningComplete works :: "'t \<Rightarrow> bool"
  assumes "\<not> meaningComplete early"
    "meaningComplete finish"
    "\<forall> t. works t \<longleftrightarrow> meaningComplete t"
  shows "(\<not> works early \<and> works finish) \<and> early \<noteq> finish"
  by (rule a_successively_spoken_form_can_acquire_its_efficacy_only_at_the_completion_of_its_meaning[where early=early and finalPoint=finish and meaningComplete=meaningComplete and effective=works, OF assms(1-3)])

lemma ambroses_argument_from_creation_to_conversion_compares_the_divine_words_power_over_two_different_effects:
  fixes word :: "'a"
    and canCreate canConvert :: "'a \<Rightarrow> bool"
  assumes "canCreate word"
    "\<forall> a. canCreate a \<longrightarrow> canConvert a"
  shows "canCreate word \<and> canConvert word"
  using assms by blast

lemma the_ministers_words_receive_their_efficacy_from_christs_command_under_the_articles_instrumental_account:
  fixes words :: "'e"
    and spokenAsChrist receives acts :: "'e \<Rightarrow> bool"
  assumes "spokenAsChrist words"
    "\<forall> x. spokenAsChrist x \<longrightarrow> receives x"
    "\<forall> x. receives x \<longrightarrow> acts x"
  shows "acts words"
  by (rule words_can_have_instrumental_efficacy_when_the_power_is_received_from_christ[where ministerialWords=words and utteredInChristsPerson=spokenAsChrist and receivesPower=receives and instrumentallyEffective=acts, OF assms(1-3)])

lemma the_pronoun_would_force_an_identification_of_bread_with_body_if_its_referent_were_rigidly_fixed_as_bread_when_first_pronounced:
  fixes indicated bread body :: "'e"
  assumes "indicated = bread"
    "bread \<noteq> body"
  shows "indicated \<noteq> body"
  using assms by metis

lemma the_demonstrative_can_track_what_is_under_the_appearances_without_asserting_the_survival_of_bread_at_completion:
  fixes gift :: "'e"
    and before after :: "'t"
    and bread body :: "'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes "bread gift before"
    "body gift after"
    "\<not> bread gift after"
  shows "(\<exists> x. bread x before \<and> body x after) \<and> \<not> (\<forall> x. body x after \<longrightarrow> bread x after) \<and> before \<noteq> after"
  by (rule a_demonstrative_tracking_the_gift_across_the_change_does_not_predicate_the_body_of_still_existing_bread[where gift=gift and before=before and after=after and bread=bread and body=body, OF assms(1-3)])

lemma if_sensible_demonstration_always_picked_out_the_accidents_the_words_could_identify_neither_the_body_nor_its_own_accidents:
  fixes referent appearance body :: "'e"
  assumes "referent = appearance"
    "appearance \<noteq> body"
  shows "referent \<noteq> body"
  using assms by metis

lemma an_appearance_can_supply_the_point_of_demonstration_without_being_the_thing_demonstrated_or_inhering_in_it:
  fixes appearance :: "'f"
    and body :: "'e"
    and indicated :: "'f \<Rightarrow> 'e"
    and inheres :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "indicated appearance = body"
    "\<not> inheres appearance body"
  shows "indicated appearance = body \<and> \<not> (\<forall> f. inheres f (indicated f))"
  using assms by metis

lemma causal_priority_would_make_the_signification_temporally_earlier_only_under_a_rule_identifying_the_two_orders:
  fixes saying conversion :: "'e"
    and time :: "'e \<Rightarrow> 't"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "causes saying conversion"
    "\<forall> x y. causes x y \<longrightarrow> time x \<noteq> time y"
  shows "time saying \<noteq> time conversion"
  using assms by blast

lemma simultaneous_cause_and_effect_supply_a_counterexample_to_temporal_priority_as_a_condition_of_all_natural_priority:
  fixes saying gift :: "'e"
    and naturalPriority :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and time :: "'e \<Rightarrow> 't"
  assumes "naturalPriority saying gift"
    "time saying = time gift"
  shows "naturalPriority saying gift \<and> \<not> (\<forall> x y. naturalPriority x y \<longrightarrow> time x \<noteq> time y)"
  using assms by blast

lemma the_inference_to_the_truth_of_the_words_depends_on_the_person_speaking_and_the_testimony_of_john:
  fixes saying :: "'u"
    and christ :: "'p"
    and spokenAs :: "'u \<Rightarrow> 'p"
    and truthfulSpeaker :: "'p \<Rightarrow> bool"
    and trueSaying :: "'u \<Rightarrow> bool"
  assumes "spokenAs saying = christ"
    "truthfulSpeaker christ"
    "\<forall> u. truthfulSpeaker (spokenAs u) \<longrightarrow> trueSaying u"
  shows "trueSaying saying"
  using assms by metis

lemma an_effective_utterance_can_make_a_previously_untrue_predication_true_at_completion_and_therefore_does_more_than_repeat_a_tautology:
  fixes before after :: "'t"
    and claim selfIdentity :: "'t \<Rightarrow> bool"
  assumes "\<not> claim before"
    "claim after"
    "\<forall> t. selfIdentity t"
  shows "(claim after \<and> \<not> claim before) \<and> \<not> (\<forall> t. claim t \<longleftrightarrow> selfIdentity t)"
  using assms by blast

lemma an_earlier_presence_of_the_body_would_require_bloodlessness_only_if_blood_were_present_exclusively_by_the_separate_chalice_formula:
  fixes first :: "'t"
    and body blood chaliceDone :: "'t \<Rightarrow> bool"
  assumes "body first"
    "\<not> chaliceDone first"
    "\<forall> t. blood t \<longrightarrow> chaliceDone t"
  shows "body first \<and> \<not> blood first"
  using assms by blast

lemma the_direct_terms_of_bread_and_wine_can_differ_while_the_body_and_blood_are_already_joined_in_the_risen_christ:
  fixes first secondForm :: "'a"
    and bread wine :: "'s"
    and kind :: "'a \<Rightarrow> 's"
    and united :: "'a \<Rightarrow> bool"
  assumes "kind first = bread"
    "kind secondForm = wine"
    "bread \<noteq> wine"
    "united secondForm"
  shows "(kind first \<noteq> kind secondForm \<and> first \<noteq> secondForm) \<and> united secondForm"
  by (rule the_second_act_can_terminate_directly_in_blood_while_the_body_is_present_through_actual_union[where overBread=first and overWine=secondForm and bread=bread and wine=wine and kind=kind and presentByUnion=united, OF assms(1-4)])

lemma the_analogy_with_three_immersions_requires_the_two_eucharistic_forms_to_contribute_to_one_simple_effect_in_the_same_way:
  fixes eucharist :: "'r"
    and oneRite waitsForAll :: "'r \<Rightarrow> bool"
  assumes "oneRite eucharist"
    "\<forall> r. oneRite r \<longrightarrow> waitsForAll r"
  shows "waitsForAll eucharist"
  using assms by blast

lemma a_whole_with_two_perfections_can_lack_its_full_complement_when_the_first_of_its_parts_is_already_complete:
  fixes first :: "'t"
    and food drink whole :: "'t \<Rightarrow> bool"
  assumes "food first"
    "\<not> drink first"
    "\<forall> t. whole t \<longleftrightarrow> food t \<and> drink t"
  shows "food first \<and> \<not> whole first \<and> \<not> (\<forall> t. food t \<longrightarrow> whole t)"
  using assms by blast

lemma the_delay_until_the_last_word_of_one_formula_would_delay_the_first_formula_until_the_chalice_only_if_both_belonged_to_one_assertion:
  fixes bread :: "'f"
    and partOfOneSentence waitsForChalice :: "'f \<Rightarrow> bool"
  assumes "partOfOneSentence bread"
    "\<forall> f. partOfOneSentence f \<longrightarrow> waitsForChalice f"
  shows "waitsForChalice bread"
  using assms by blast

lemma several_words_completing_one_assertion_differ_from_two_formulas_each_completing_its_own_assertion:
  fixes firstWord lastWord chaliceWord :: "'u"
    and sentence :: "'u \<Rightarrow> 's"
  assumes "sentence firstWord = sentence lastWord"
    "sentence lastWord \<noteq> sentence chaliceWord"
  shows "sentence firstWord \<noteq> sentence chaliceWord \<and> sentence firstWord = sentence lastWord"
  using assms by metis

lemma the_elevation_for_adoration_supplies_a_witness_before_the_chalice_if_the_practice_presupposes_current_presence:
  fixes first :: "'t"
    and adored fitting present chaliceDone :: "'t \<Rightarrow> bool"
  assumes "adored first \<and> fitting first"
    "\<not> chaliceDone first"
    "\<forall> t. adored t \<longrightarrow> fitting t \<longrightarrow> present t"
  shows "\<exists> t. present t \<and> \<not> chaliceDone t"
  using assms by blast

lemma a_true_present_tense_assertion_at_completion_excludes_deferral_of_its_signified_effect_to_the_second_formula:
  fixes first :: "'t"
    and completeTruePresence gift chaliceDone :: "'t \<Rightarrow> bool"
  assumes "completeTruePresence first"
    "\<forall> t. completeTruePresence t \<longrightarrow> gift t"
    "\<not> chaliceDone first"
  shows "(gift first \<and> \<not> chaliceDone first) \<and> \<not> (\<forall> t. gift t \<longrightarrow> chaliceDone t)"
  using assms by blast

end
