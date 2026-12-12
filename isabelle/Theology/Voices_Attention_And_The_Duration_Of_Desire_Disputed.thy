theory Voices_Attention_And_The_Duration_Of_Desire_Disputed
  imports Who_Can_Petition_And_What_The_Saints_Can_Ask_Disputed
begin

lemma knowledge_of_the_heart_would_make_a_voice_useless_if_its_only_office_were_to_inform_god:
  fixes knownToGod needsVoiceToInformGod :: "'n \<Rightarrow> bool"
    and desire :: "'n"
  assumes "knownToGod desire"
    "\<forall> n. needsVoiceToInformGod n \<longrightarrow> \<not> knownToGod n"
  shows "\<not> needsVoiceToInformGod desire"
  using assms by blast

lemma the_objection_from_distraction_requires_all_audible_prayer_to_hinder_mental_ascent:
  fixes vocal distracts assistsAscent :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. vocal a \<longrightarrow> distracts a"
    "\<forall> a. distracts a \<longrightarrow> \<not> assistsAscent a"
  shows "\<forall> a. vocal a \<longrightarrow> \<not> assistsAscent a"
  using assms by blast

lemma the_inner_room_in_matthew_would_rule_out_voice_only_if_audibility_defeated_the_prescribed_secrecy:
  fixes vocal audible keepsSecrecy :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "vocal prayer"
    "\<forall> a. vocal a \<longrightarrow> audible a"
    "\<forall> a. audible a \<longrightarrow> \<not> keepsSecrecy a"
  shows "\<not> keepsSecrecy prayer"
  using assms by blast

lemma the_psalms_explicit_cry_with_the_voice_is_an_instance_of_a_vocal_petition:
  fixes vocal petition :: "'a \<Rightarrow> bool"
    and cry :: "'a"
  assumes "vocal cry"
    "petition cry"
  shows "\<exists> a. vocal a \<and> petition a"
  using assms by blast

lemma an_audible_petition_can_direct_the_listeners_attention_to_what_is_already_known_to_god:
  fixes directsAttention knowsAlready :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and listener god :: "'p"
    and need :: "'n"
  assumes "directsAttention listener need"
    "knowsAlready god need"
  shows "\<exists> n. directsAttention listener n \<and> knowsAlready god n"
  using assms by blast

lemma words_can_draw_attention_to_the_object_of_prayer_or_away_from_it_according_to_their_content:
  fixes audible drawsAttentionToPrayer distracts :: "'w \<Rightarrow> bool"
    and prayerWord unrelatedWord :: "'w"
  assumes "audible prayerWord"
    "drawsAttentionToPrayer prayerWord"
    "audible unrelatedWord"
    "distracts unrelatedWord"
  shows "(\<exists> w. audible w \<and> drawsAttentionToPrayer w) \<and> (\<exists> w. audible w \<and> distracts w)"
  using assms by blast

lemma being_seen_during_prayer_does_not_entail_praying_in_order_to_be_seen:
  fixes seenByOthers intendsDisplay :: "'a \<Rightarrow> bool"
    and publicPrayer :: "'a"
  assumes "seenByOthers publicPrayer"
    "\<not> intendsDisplay publicPrayer"
  shows "\<not> (\<forall> a. seenByOthers a \<longrightarrow> intendsDisplay a)"
  using assms by blast

lemma the_objection_from_john_requires_uninterrupted_attention_for_every_instance_of_prayer_in_spirit:
  fixes fittingPrayer inSpirit attentiveThroughout :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fittingPrayer a \<longrightarrow> inSpirit a"
    "\<forall> a. inSpirit a \<longrightarrow> attentiveThroughout a"
  shows "\<forall> a. fittingPrayer a \<longrightarrow> attentiveThroughout a"
  using assms by blast

lemma an_account_of_prayer_as_ascent_rules_out_every_lapse_only_if_the_ascent_must_be_actual_at_every_moment:
  fixes prayer ascentThroughout attentiveThroughout :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. prayer a \<longrightarrow> ascentThroughout a"
    "\<forall> a. ascentThroughout a \<longrightarrow> attentiveThroughout a"
  shows "\<forall> a. prayer a \<longrightarrow> attentiveThroughout a"
  using assms by blast

lemma a_charge_of_mockery_from_distraction_requires_a_lapse_to_manifest_contempt:
  fixes wanders deliberateDisregard culpable :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "wanders prayer"
    "\<forall> a. wanders a \<longrightarrow> deliberateDisregard a"
    "\<forall> a. deliberateDisregard a \<longrightarrow> culpable a"
  shows "culpable prayer"
  using assms by blast

lemma the_psalms_departing_heart_is_read_as_distraction_even_in_a_holy_person_at_prayer:
  fixes holyPrayer unbrokenAttention :: "'a \<Rightarrow> bool"
    and psalmistsPrayer :: "'a"
  assumes "holyPrayer psalmistsPrayer"
    "\<not> unbrokenAttention psalmistsPrayer"
  shows "\<not> (\<forall> a. holyPrayer a \<longrightarrow> unbrokenAttention a)"
  using assms by blast

lemma a_prayer_begun_at_the_prompting_of_the_spirit_can_later_suffer_a_lapse_from_weakness:
  fixes begunFromSpirit laterLapse praysInSpirit :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "begunFromSpirit prayer"
    "laterLapse prayer"
    "\<forall> a. begunFromSpirit a \<longrightarrow> praysInSpirit a"
  shows "praysInSpirit prayer \<and> laterLapse prayer"
  using assms by blast

lemma mental_ascent_at_the_beginning_of_prayer_does_not_imply_its_unbroken_continuation:
  fixes attending :: "'t \<Rightarrow> bool"
    and beginning later :: "'t"
  assumes "attending beginning"
    "\<not> attending later"
  shows "(\<exists> t. attending t) \<and> \<not> (\<forall> t. attending t)"
  using assms by blast

lemma an_unintended_lapse_can_leave_merit_while_interrupting_present_refreshment:
  fixes initialCharitableIntention meritorious attentive presentRefreshment :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "initialCharitableIntention prayer"
    "\<forall> a. initialCharitableIntention a \<longrightarrow> meritorious a"
    "\<forall> a. presentRefreshment a \<longrightarrow> attentive a"
    "\<not> attentive prayer"
  shows "meritorious prayer \<and> \<not> presentRefreshment prayer"
  using assms by (rule initial_intention_and_actual_attention_ground_different_effects)

lemma the_objection_from_many_words_identifies_every_long_prayer_with_useless_verbosity:
  fixes longPrayer verbose fitting :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. longPrayer a \<longrightarrow> verbose a"
    "\<forall> a. verbose a \<longrightarrow> \<not> fitting a"
  shows "\<forall> a. longPrayer a \<longrightarrow> \<not> fitting a"
  using assms by blast

lemma the_psalms_single_desire_restricts_the_number_of_objects_and_only_indirectly_the_duration:
  fixes seeksOne longPetition :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "seeksOne prayer"
    "\<forall> a. longPetition a \<longrightarrow> \<not> seeksOne a"
  shows "\<not> longPetition prayer"
  using assms by blast

lemma the_argument_from_the_lords_prayer_needs_its_form_to_set_a_limit_on_every_word_that_can_be_said:
  fixes occursInReceivedForm permittedWording :: "'w \<Rightarrow> bool"
    and expression :: "'w"
  assumes "\<not> occursInReceivedForm expression"
    "\<forall> w. permittedWording w \<longrightarrow> occursInReceivedForm w"
  shows "\<not> permittedWording expression"
  using assms by blast

lemma luke_and_first_thessalonians_supply_the_injunction_of_perseverance_used_in_the_contrary:
  fixes enjoinsPersistence :: "'t \<Rightarrow> bool"
    and luke paulineLetter :: "'t"
  assumes "enjoinsPersistence luke"
    "enjoinsPersistence paulineLetter"
    "luke \<noteq> paulineLetter"
  shows "\<exists> a b. enjoinsPersistence a \<and> enjoinsPersistence b \<and> a \<noteq> b"
  using assms by blast

lemma duration_of_affection_and_number_of_superfluous_words_are_separate_measures_of_prayer:
  fixes lengthyAffection redundantSpeech :: "'a \<Rightarrow> bool"
    and sustainedPrayer :: "'a"
  assumes "lengthyAffection sustainedPrayer"
    "\<not> redundantSpeech sustainedPrayer"
  shows "\<not> (\<forall> a. lengthyAffection a \<longrightarrow> redundantSpeech a)"
  using assms by blast

lemma the_same_object_can_be_desired_at_distinct_times:
  fixes desiredAt :: "'t \<Rightarrow> 'g"
    and earlier later :: "'t"
    and singleGood :: "'g"
  assumes "earlier \<noteq> later"
    "desiredAt earlier = singleGood"
    "desiredAt later = singleGood"
  shows "\<exists> a b. a \<noteq> b \<and> desiredAt a = desiredAt b"
  using assms by metis

lemma different_words_can_express_the_same_object_set_by_the_lords_prayer:
  fixes intendedGood :: "'w \<Rightarrow> 'g"
    and canonicalWords otherWords :: "'w"
    and good :: "'g"
  assumes "canonicalWords \<noteq> otherWords"
    "intendedGood canonicalWords = good"
    "intendedGood otherWords = good"
  shows "canonicalWords \<noteq> otherWords \<and> intendedGood canonicalWords = intendedGood otherWords"
  using assms by metis

lemma continuity_of_charitable_desire_can_hold_during_an_interval_given_to_a_different_duty:
  fixes desireContinues actuallyPrays otherwiseOccupied :: "'t \<Rightarrow> bool"
    and moment :: "'t"
  assumes "\<forall> t. desireContinues t"
    "otherwiseOccupied moment"
    "\<forall> t. otherwiseOccupied t \<longrightarrow> \<not> actuallyPrays t"
  shows "\<exists> t. desireContinues t \<and> \<not> actuallyPrays t"
  using assms by (rule continuing_charitable_desire_is_compatible_with_intervals_between_prayers)

end
