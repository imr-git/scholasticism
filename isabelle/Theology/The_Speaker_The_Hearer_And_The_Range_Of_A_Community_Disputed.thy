theory The_Speaker_The_Hearer_And_The_Range_Of_A_Community_Disputed
  imports Speech_Across_Languages The_Witness_Of_Paul_The_Living_Body_And_The_Limit_Of_A_Report_Disputed
begin

lemma the_speech_required_to_teach_in_every_language_does_not_require_equal_eloquence_in_every_language:
  fixes sufficient polished :: "'l \<Rightarrow> bool"
    and nativeSpeech another :: "'l"
  assumes "\<forall> l. sufficient l"
    "polished nativeSpeech \<and> \<not> polished another"
  shows "sufficient another \<and> nativeSpeech \<noteq> another \<and> \<not> (\<forall> l. sufficient l \<longrightarrow> polished l)"
  using assms by metis

lemma all_hearers_understanding_a_single_speaker_does_not_supply_the_speakers_understanding_of_their_answers:
  fixes hearsSpeaker speakerHears :: "'p \<Rightarrow> bool"
    and other :: "'p"
  assumes "\<forall> p. hearsSpeaker p"
    "\<not> speakerHears other"
  shows "(\<forall> p. hearsSpeaker p) \<and> \<not> (\<forall> p. hearsSpeaker p \<longrightarrow> speakerHears p)"
  using assms by blast

lemma every_language_can_be_spoken_in_a_church_whose_members_each_speak_only_their_own_language:
 "(\<forall>language::bool. \<exists>speaker::bool. speaker=language) \<and> \<not>(\<exists>speaker::bool. \<forall>language::bool. speaker=language)"
 by auto

lemma the_intelligible_language_received_by_each_hearer_supplies_the_witness_needed_for_the_mission:
  fixes understands speaks :: "'n \<Rightarrow> 'l \<Rightarrow> bool"
    and accessible :: "'n \<Rightarrow> bool"
  assumes "\<forall> n. \<exists> l. speaks n l \<and> understands n l"
    "\<forall> n l. speaks n l \<longrightarrow> understands n l \<longrightarrow> accessible n"
  shows "\<forall> n. accessible n"
  by (rule a_universal_teaching_mission_requires_a_means_of_reaching_each_hearer[where understands=understands and speaks=speaks and accessible=accessible, OF assms])

lemma knowing_enough_to_teach_the_faith_does_not_imply_every_acquired_refinement_of_diction:
  fixes sufficient polished :: "'l \<Rightarrow> bool"
    and nativeSpeech another :: "'l"
  assumes "\<forall> l. sufficient l"
    "polished nativeSpeech \<and> \<not> polished another"
  shows "sufficient another \<and> nativeSpeech \<noteq> another \<and> \<not> (\<forall> l. sufficient l \<longrightarrow> polished l)"
  by (rule the_speech_required_to_teach_in_every_language_does_not_require_equal_eloquence_in_every_language[where sufficient=sufficient and polished=polished and nativeSpeech=nativeSpeech and another=another, OF assms])

lemma the_two_interpretations_of_pentecost_differ_in_the_location_of_the_linguistic_competence:
  fixes hearsSpeaker speakerHears :: "'p \<Rightarrow> bool"
    and other :: "'p"
  assumes "\<forall> p. hearsSpeaker p"
    "\<not> speakerHears other"
  shows "(\<forall> p. hearsSpeaker p) \<and> \<not> (\<forall> p. hearsSpeaker p \<longrightarrow> speakerHears p)"
  by (rule all_hearers_understanding_a_single_speaker_does_not_supply_the_speakers_understanding_of_their_answers[where hearsSpeaker=hearsSpeaker and speakerHears=speakerHears and other=other, OF assms])

lemma augustines_distributed_gift_does_not_require_an_individual_who_speaks_every_language:
 "\<not>(\<exists>speaker::bool. \<forall>language::bool. speaker=language)"
 by (rule conjunct2[OF every_language_can_be_spoken_in_a_church_whose_members_each_speak_only_their_own_language])

lemma adding_outward_speech_can_complete_a_communitys_work_without_making_that_part_greater_than_illumination:
  fixes earlier later :: "'g \<Rightarrow> bool"
    and prophecy tongues :: "'g"
  assumes "earlier prophecy"
    "\<forall> g. earlier g \<longrightarrow> later g"
    "later tongues \<and> \<not> earlier tongues"
  shows "later prophecy \<and> later tongues \<and> prophecy \<noteq> tongues"
  using assms by metis

lemma address_to_god_and_instruction_of_ones_neighbor_can_belong_to_the_same_prophetic_act:
  fixes divine heard promotes :: "'e \<Rightarrow> bool"
    and tongue prophetic :: "'e"
  assumes "divine tongue \<and> \<not> heard tongue"
    "divine prophetic \<and> heard prophetic"
    "\<forall> e. promotes e \<longrightarrow> heard e"
  shows "(divine prophetic \<and> heard prophetic) \<and> \<not> promotes tongue"
  using assms by blast

lemma a_disclosure_can_be_intermittent_even_when_a_linguistic_skill_remains_available:
  fixes inspired canSpeak :: "'t \<Rightarrow> bool"
    and standing :: "bool"
    and first later :: "'t"
  assumes "inspired first"
    "\<not> inspired later"
    "standing \<longrightarrow> (\<forall> t. inspired t)"
    "canSpeak later"
  shows "((\<exists> t. inspired t) \<and> \<not> standing) \<and> canSpeak later"
proof
 show "(\<exists>t. inspired t) \<and> \<not>standing"
 by (rule intermittent_illumination_fails_the_condition_for_a_standing_habit[where illumined=inspired and permanent=standing and first=first and later=later, OF assms(1-3)])
 show "canSpeak later" by (rule assms(4))
qed

lemma listing_a_gift_after_languages_can_mark_its_application_to_languages_without_ranking_it_below_them:
  fixes listedAfter extendsTo preferredTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and interpretiveGift tongues :: "'g"
  assumes "listedAfter interpretiveGift tongues"
    "extendsTo interpretiveGift tongues"
    "preferredTo interpretiveGift tongues"
  shows "extendsTo interpretiveGift tongues \<and> \<not> (\<forall> a b. listedAfter a b \<longrightarrow> \<not> preferredTo a b)"
  using assms by blast

lemma pauls_comparison_of_tongues_and_prophecy_distinguishes_instruction_from_uninterpreted_utterance:
  fixes speaks understood edifies :: "'e \<Rightarrow> bool"
    and utterance :: "'e"
  assumes "speaks utterance"
    "\<not> understood utterance"
    "\<forall> e. edifies e \<longrightarrow> understood e"
  shows "\<not> (\<forall> e. speaks e \<longrightarrow> edifies e)"
  by (rule an_uninterpreted_utterance_can_fail_to_edify_its_hearer[where speaksInTongue=speaks and understands=understood and edified=edifies and utterance=utterance, OF assms])

lemma the_new_testament_list_includes_prophetic_disclosure_along_with_the_new_outward_signs_of_language:
  fixes earlier later :: "'g \<Rightarrow> bool"
    and prophecy tongues :: "'g"
  assumes "earlier prophecy"
    "\<forall> g. earlier g \<longrightarrow> later g"
    "later tongues \<and> \<not> earlier tongues"
  shows "later prophecy \<and> later tongues \<and> prophecy \<noteq> tongues"
  by (rule adding_outward_speech_can_complete_a_communitys_work_without_making_that_part_greater_than_illumination[where earlier=earlier and later=later and prophecy=prophecy and tongues=tongues, OF assms])

lemma the_direction_of_the_mind_to_god_can_coexist_with_the_edification_of_a_neighbor_who_understands:
  fixes divine heard promotes :: "'e \<Rightarrow> bool"
    and tongue prophetic :: "'e"
  assumes "divine tongue \<and> \<not> heard tongue"
    "divine prophetic \<and> heard prophetic"
    "\<forall> e. promotes e \<longrightarrow> heard e"
  shows "(divine prophetic \<and> heard prophetic) \<and> \<not> promotes tongue"
  by (rule address_to_god_and_instruction_of_ones_neighbor_can_belong_to_the_same_prophetic_act[where divine=divine and heard=heard and promotes=promotes and tongue=tongue and prophetic=prophetic, OF assms])

lemma limited_linguistic_knowledge_can_be_habitual_while_revelation_of_a_wider_subject_remains_occasional:
  fixes inspired canSpeak :: "'t \<Rightarrow> bool"
    and standing :: "bool"
    and first later :: "'t"
  assumes "inspired first"
    "\<not> inspired later"
    "standing \<longrightarrow> (\<forall> t. inspired t)"
    "canSpeak later"
  shows "((\<exists> t. inspired t) \<and> \<not> standing) \<and> canSpeak later"
  by (rule a_disclosure_can_be_intermittent_even_when_a_linguistic_skill_remains_available[where inspired=inspired and canSpeak=canSpeak and standing=standing and first=first and later=later, OF assms])

lemma an_interpretation_can_explain_a_difficult_matter_an_unfamiliar_word_or_a_figure:
  fixes listedAfter extendsTo preferredTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and interpretiveGift tongues :: "'g"
  assumes "listedAfter interpretiveGift tongues"
    "extendsTo interpretiveGift tongues"
    "preferredTo interpretiveGift tongues"
  shows "extendsTo interpretiveGift tongues \<and> \<not> (\<forall> a b. listedAfter a b \<longrightarrow> \<not> preferredTo a b)"
  by (rule listing_a_gift_after_languages_can_mark_its_application_to_languages_without_ranking_it_below_them[where listedAfter=listedAfter and extendsTo=extendsTo and preferredTo=preferredTo and interpretiveGift=interpretiveGift and tongues=tongues, OF assms])

end
