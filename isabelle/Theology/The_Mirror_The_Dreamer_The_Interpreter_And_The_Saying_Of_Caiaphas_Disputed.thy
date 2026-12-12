theory The_Mirror_The_Dreamer_The_Interpreter_And_The_Saying_Of_Caiaphas_Disputed
  imports Modes_Of_Prophetic_Knowledge Lombard_Conversion_And_Penance The_Prophets_Office_The_Source_Of_Truth_And_The_Speech_Of_Balaam_Disputed
begin

lemma reading_in_the_book_of_foreknowledge_need_not_be_direct_vision_of_the_essence:
  fixes receivesLikeness knowsByImage seesEssence :: "'p \<Rightarrow> bool"
    and prophet :: "'p"
  assumes "receivesLikeness prophet"
    "\<forall> p. receivesLikeness p \<longrightarrow> knowsByImage p"
    "\<not> seesEssence prophet"
  shows "\<exists> p. knowsByImage p \<and> \<not> seesEssence p"
  by (rule a_representation_of_divine_knowledge_is_distinct_from_vision_of_the_divine_essence[where receivesLikeness=receivesLikeness and knowsThroughImage=knowsByImage and seesEssence=seesEssence and prophet=prophet, OF assms])

lemma a_mind_can_recognize_a_truth_about_itself_by_a_received_likeness_without_seeing_its_exemplar_in_itself:
  fixes receives knowsSelf seesExemplar :: "'p \<Rightarrow> bool"
    and mind :: "'p"
  assumes "receives mind"
    "\<forall> p. receives p \<longrightarrow> knowsSelf p"
    "\<not> seesExemplar mind"
  shows "\<exists> p. knowsSelf p \<and> \<not> seesExemplar p"
  by (rule reading_in_the_book_of_foreknowledge_need_not_be_direct_vision_of_the_essence[where receivesLikeness=receives and knowsByImage=knowsSelf and seesEssence=seesExemplar and prophet=mind, OF assms])

lemma truth_of_a_message_about_a_contingent_event_need_not_include_the_vision_of_the_source_from_which_it_comes:
  fixes knownByGod disclosed received :: "'c \<Rightarrow> bool"
    and future other :: "'c"
  assumes "disclosed future"
    "\<not> disclosed other"
    "knownByGod other"
    "\<forall> c. received c \<longleftrightarrow> disclosed c"
  shows "received future \<and> \<not> (\<forall> c. knownByGod c \<longrightarrow> received c)"
  by (rule receiving_one_disclosure_does_not_give_all_the_contents_of_its_source[where knownToTeacher=knownByGod and disclosed=disclosed and knownFromRevelation=received and one=future and another=other, OF assms])

lemma the_passing_of_prophecy_in_first_corinthians_and_the_endurance_of_beatific_vision_distinguish_their_modes:
  fixes prophecy seesEssence :: "'t \<Rightarrow> bool"
    and fulfillment :: "'t"
  assumes "\<not> prophecy fulfillment"
    "seesEssence fulfillment"
  shows "\<not> (\<forall> t. prophecy t \<longleftrightarrow> seesEssence t)"
  using assms by blast

lemma the_truth_reflected_from_the_book_of_foreknowledge_gives_a_mediated_reading_of_the_gloss:
  fixes reflects knowsByImage seesEssence :: "'p \<Rightarrow> bool"
    and reader :: "'p"
  assumes "reflects reader"
    "\<forall> p. reflects p \<longrightarrow> knowsByImage p"
    "\<not> seesEssence reader"
  shows "\<exists> p. knowsByImage p \<and> \<not> seesEssence p"
  by (rule reading_in_the_book_of_foreknowledge_need_not_be_direct_vision_of_the_essence[where receivesLikeness=reflects and knowsByImage=knowsByImage and seesEssence=seesEssence and prophet=reader, OF assms])

lemma the_minds_knowledge_of_itself_can_be_an_effect_of_a_likeness_of_the_first_truth:
  fixes receives knowsSelf seesExemplar :: "'p \<Rightarrow> bool"
    and mind :: "'p"
  assumes "receives mind"
    "\<forall> p. receives p \<longrightarrow> knowsSelf p"
    "\<not> seesExemplar mind"
  shows "\<exists> p. knowsSelf p \<and> \<not> seesExemplar p"
  by (rule a_mind_can_recognize_a_truth_about_itself_by_a_received_likeness_without_seeing_its_exemplar_in_itself[where receives=receives and knowsSelf=knowsSelf and seesExemplar=seesExemplar and mind=mind, OF assms])

lemma a_likeness_can_preserve_the_truth_of_what_is_communicated_without_giving_direct_vision_of_the_teacher:
  fixes communicates :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and trueOf :: "'c \<Rightarrow> bool"
    and seesEssence :: "'p \<Rightarrow> bool"
    and prophet :: "'p"
    and event :: "'c"
  assumes "communicates prophet event"
    "\<forall> p c. communicates p c \<longrightarrow> trueOf c"
    "\<not> seesEssence prophet"
  shows "(\<exists> c. communicates prophet c \<and> trueOf c) \<and> \<not> seesEssence prophet"
  using assms by blast

lemma the_presence_of_experienced_images_in_one_message_cannot_rule_out_another_received_form:
  fixes familiar rearranged whollyNew :: "'f \<Rightarrow> bool"
    and figure further :: "'f"
  assumes "familiar figure \<and> rearranged figure"
    "whollyNew further"
    "\<forall> f. whollyNew f \<longrightarrow> \<not> familiar f"
  shows "(\<exists> f. familiar f \<and> rearranged f) \<and> figure \<noteq> further"
  using assms by metis

lemma augustines_priority_of_understanding_distinguishes_receiving_pharaohs_dream_from_josephs_judgment:
  fixes saw interprets :: "'p \<Rightarrow> 'i \<Rightarrow> bool"
    and newImage :: "'p \<Rightarrow> bool"
    and pharaoh joseph :: "'p"
    and dream :: "'i"
  assumes "saw pharaoh dream"
    "interprets joseph dream"
    "\<not> newImage joseph"
  shows "saw pharaoh dream \<and> \<not> (\<forall> p. interprets p dream \<longrightarrow> newImage p)"
  by (rule prophetic_judgment_can_interpret_an_image_received_by_another_person[where saw=saw and interprets=interprets and receivedFreshImage=newImage and dreamer=pharaoh and interpreter=joseph and dream=dream, OF assms])

lemma an_ability_to_form_individual_images_does_not_provide_every_significant_ordering_of_them:
 fixes a b :: "'s" assumes "a \<noteq> b"
 shows "(\<forall>s. (s=a \<or> s=b) \<longleftrightarrow> (s=b \<or> s=a)) \<and> [a,b] \<noteq> [b,a]"
 using assms by auto

lemma hoseas_variety_of_similitudes_is_compatible_with_one_prophetic_light:
  fixes form :: "'c \<Rightarrow> 'k"
    and light :: "'c \<Rightarrow> 'l"
    and first second :: "'c"
    and source :: "'l"
  assumes "form first \<noteq> form second"
    "light first = source \<and> light second = source"
  shows "form first \<noteq> form second \<and> light first = light second"
  by (rule different_objects_of_disclosure_do_not_necessarily_have_different_sources_of_illumination[where kind=form and light=light and past=first and future=second and source=source, OF assms])

lemma past_experience_contributes_when_a_familiar_image_is_arranged_to_express_a_revealed_truth:
  fixes familiar arranged whollyNew :: "'f \<Rightarrow> bool"
    and learned infused :: "'f"
  assumes "familiar learned \<and> arranged learned"
    "whollyNew infused"
    "\<forall> f. whollyNew f \<longrightarrow> \<not> familiar f"
  shows "(\<exists> f. familiar f \<and> arranged f) \<and> learned \<noteq> infused"
  by (rule the_presence_of_experienced_images_in_one_message_cannot_rule_out_another_received_form[where familiar=familiar and rearranged=arranged and whollyNew=whollyNew and figure=learned and further=infused, OF assms])

lemma an_intelligible_likeness_can_mediate_intellectual_judgment_without_being_a_corporeal_image:
  fixes intelligible bodily mediates :: "'f \<Rightarrow> bool"
    and form :: "'f"
  assumes "intelligible form \<and> \<not> bodily form"
    "mediates form"
  shows "(\<exists> f. mediates f \<and> intelligible f) \<and> \<not> (\<forall> f. mediates f \<longrightarrow> bodily f)"
  using assms by blast

lemma ordering_images_to_signify_a_truth_exceeding_the_intellect_is_a_further_act_than_having_the_images:
 fixes a b :: "'s" assumes "a \<noteq> b"
 shows "[a,b] \<noteq> [b,a] \<and> (\<forall>s. (s=a \<or> s=b) \<longleftrightarrow> (s=b \<or> s=a))"
 using an_ability_to_form_individual_images_does_not_provide_every_significant_ordering_of_them[OF assms] by blast

lemma numbers_twelves_dream_or_vision_does_not_exhaust_the_ways_a_revelation_can_use_the_senses:
  fixes externalSign sensed revelation :: "'e \<Rightarrow> bool"
    and vision :: "'e"
  assumes "externalSign vision"
    "revelation vision"
    "\<forall> e. externalSign e \<longrightarrow> sensed e"
  shows "\<not> (\<forall> e. revelation e \<longrightarrow> \<not> sensed e)"
  by (rule revelation_through_a_visible_sign_is_compatible_with_using_the_senses[where externalSign=externalSign and sensed=sensed and revelation=revelation and vision=vision, OF assms])

lemma intense_attention_to_one_sense_can_divert_another_without_every_intense_intellectual_judgment_excluding_sense:
  fixes intense sensesActive :: "'e \<Rightarrow> bool"
    and listening judging :: "'e"
  assumes "intense listening \<and> \<not> sensesActive listening"
    "intense judging \<and> sensesActive judging"
  shows "(\<exists> e. intense e \<and> \<not> sensesActive e) \<and> \<not> (\<forall> e. intense e \<longrightarrow> \<not> sensesActive e)"
  using assms by blast

lemma reception_from_a_higher_source_and_attention_to_a_sensible_object_can_belong_to_one_judgment:
  fixes higherSource sensibleMatter :: "'e \<Rightarrow> bool"
    and judgmentAct :: "'e"
  assumes "higherSource judgmentAct"
    "sensibleMatter judgmentAct"
  shows "\<not> (\<forall> e. higherSource e \<longrightarrow> \<not> sensibleMatter e)"
  using assms by blast

lemma pauls_statement_that_prophetic_spirits_are_subject_to_prophets_first_concerns_control_over_speaking:
  fixes controlsSpeech controlsReceipt :: "'p \<Rightarrow> bool"
    and prophet :: "'p"
  assumes "controlsSpeech prophet"
    "\<not> controlsReceipt prophet"
  shows "\<not> (\<forall> p. controlsSpeech p \<longrightarrow> controlsReceipt p)"
  using assms by blast

lemma a_dream_and_a_waking_imaginative_vision_share_an_image_without_exhausting_every_case_of_revelation:
  fixes externalSign sensed revelation :: "'e \<Rightarrow> bool"
    and appearance :: "'e"
  assumes "externalSign appearance"
    "revelation appearance"
    "\<forall> e. externalSign e \<longrightarrow> sensed e"
  shows "\<not> (\<forall> e. revelation e \<longrightarrow> \<not> sensed e)"
  by (rule numbers_twelves_dream_or_vision_does_not_exhaust_the_ways_a_revelation_can_use_the_senses[where externalSign=externalSign and sensed=sensed and revelation=revelation and vision=appearance, OF assms])

lemma judgment_about_sensibles_changes_the_relation_between_attention_and_external_sense:
  fixes intense sensesActive :: "'e \<Rightarrow> bool"
    and absent visible :: "'e"
  assumes "intense absent \<and> \<not> sensesActive absent"
    "intense visible \<and> sensesActive visible"
  shows "(\<exists> e. intense e \<and> \<not> sensesActive e) \<and> \<not> (\<forall> e. intense e \<longrightarrow> \<not> sensesActive e)"
  by (rule intense_attention_to_one_sense_can_divert_another_without_every_intense_intellectual_judgment_excluding_sense[where intense=intense and sensesActive=sensesActive and listening=absent and judging=visible, OF assms])

lemma a_higher_influence_can_direct_the_mind_toward_judgment_about_the_visible_thing_before_it:
  fixes higherSource sensibleMatter :: "'e \<Rightarrow> bool"
    and judgmentAct :: "'e"
  assumes "higherSource judgmentAct"
    "sensibleMatter judgmentAct"
  shows "\<not> (\<forall> e. higherSource e \<longrightarrow> \<not> sensibleMatter e)"
  by (rule reception_from_a_higher_source_and_attention_to_a_sensible_object_can_belong_to_one_judgment[where higherSource=higherSource and sensibleMatter=sensibleMatter and judgmentAct=judgmentAct, OF assms])

lemma voluntary_announcement_and_dependence_on_a_gift_at_reception_are_consistent_in_pauls_account:
  fixes governsSpeech governsReception :: "'p \<Rightarrow> bool"
    and prophet :: "'p"
  assumes "governsSpeech prophet"
    "\<not> governsReception prophet"
  shows "\<not> (\<forall> p. governsSpeech p \<longrightarrow> governsReception p)"
  by (rule pauls_statement_that_prophetic_spirits_are_subject_to_prophets_first_concerns_control_over_speaking[where controlsSpeech=governsSpeech and controlsReceipt=governsReception and prophet=prophet, OF assms])

lemma augustines_requirement_of_intellectual_judgment_concerns_full_prophecy_in_its_recipient:
  fixes utters grasps :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and intended :: "'s \<Rightarrow> bool"
    and speaker :: "'p"
    and saying :: "'s"
  assumes "utters speaker saying"
    "intended saying"
    "\<not> grasps speaker saying"
  shows "\<not> (\<forall> s. utters speaker s \<longrightarrow> intended s \<longrightarrow> grasps speaker s)"
  by (rule uttering_a_significant_sentence_can_exceed_the_speakers_understanding[where utters=utters and grasps=grasps and intendedMeaning=intended and speaker=speaker and saying=saying, OF assms])

lemma the_certitude_of_knowing_under_a_light_does_not_show_that_every_utterance_is_an_act_of_such_knowledge:
  fixes utters understands :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and intended :: "'s \<Rightarrow> bool"
    and speaker :: "'p"
    and saying :: "'s"
  assumes "utters speaker saying"
    "intended saying"
    "\<not> understands speaker saying"
  shows "\<not> (\<forall> s. utters speaker s \<longrightarrow> intended s \<longrightarrow> understands speaker s)"
  by (rule augustines_requirement_of_intellectual_judgment_concerns_full_prophecy_in_its_recipient[where utters=utters and grasps=understands and intended=intended and speaker=speaker and saying=saying, OF assms])

lemma peters_lamp_compares_the_word_to_light_for_hearers_without_assigning_the_words_entire_significance_to_its_speaker:
  fixes grasps :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and speaker hearer :: "'p"
    and meaning :: "'c"
  assumes "grasps hearer meaning"
    "\<not> grasps speaker meaning"
  shows "speaker \<noteq> hearer \<and> \<not> (\<forall> p. grasps hearer meaning \<longrightarrow> grasps p meaning)"
  using assms by metis

lemma caiaphass_office_and_utterance_do_not_guarantee_either_his_merit_or_his_grasp_of_johns_further_interpretation:
  fixes caiaphas :: "'p"
    and highPriest prophesies goodLife :: "'p \<Rightarrow> bool"
    and says understands :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and intended :: "'s \<Rightarrow> bool"
    and saying :: "'s"
  assumes "highPriest caiaphas"
    "prophesies caiaphas"
    "\<not> goodLife caiaphas"
    "says caiaphas saying"
    "intended saying"
    "\<not> understands caiaphas saying"
  shows "\<not> (\<forall> p. highPriest p \<longrightarrow> prophesies p \<longrightarrow> goodLife p) \<and> \<not> (\<forall> s. says caiaphas s \<longrightarrow> intended s \<longrightarrow> understands caiaphas s)"
proof
 show "\<not>(\<forall>p. highPriest p \<longrightarrow> prophesies p \<longrightarrow> goodLife p)"
  by (rule caiaphas_refutes_inference_from_gift_to_merit[where caiaphas=caiaphas and prophesies=prophesies and goodLife=goodLife and highPriest=highPriest, OF assms(1-3)])
 show "\<not>(\<forall>s. says caiaphas s \<longrightarrow> intended s \<longrightarrow> understands caiaphas s)"
  by (rule uttering_a_significant_sentence_can_exceed_the_speakers_understanding[where utters=says and grasps=understands and intendedMeaning=intended and speaker=caiaphas and saying=saying, OF assms(4-6)])
qed

lemma a_prophet_who_understands_the_primary_meaning_can_still_lack_knowledge_of_a_further_intended_meaning:
  fixes grasped intended :: "'c \<Rightarrow> bool"
    and primary further :: "'c"
  assumes "grasped primary \<and> intended primary"
    "intended further \<and> \<not> grasped further"
  shows "grasped primary \<and> primary \<noteq> further \<and> \<not> (\<forall> c. intended c \<longrightarrow> grasped c)"
  using assms by metis

end
