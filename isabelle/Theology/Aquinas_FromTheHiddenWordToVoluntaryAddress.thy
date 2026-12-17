theory Aquinas_FromTheHiddenWordToVoluntaryAddress
  imports Aquinas_WhatAHeavenlyTeacherSharesAndWhatItsPupilReceives
begin

lemma the_visibility_of_the_resurrected_persons_glory_leaves_a_separate_condition_for_recognizing_a_freely_concealed_thought:
  fixes first second :: "'person"
    and glory secret :: "'person \<Rightarrow> 'kind"
  assumes "glory first = glory second"
    "secret first \<noteq> secret second"
  shows "first \<noteq> second \<and> \<not> (\<exists>decode. decode (glory first) = secret first \<and> decode (glory second) = secret second)"
  using removal_of_bodily_opacity_can_disclose_glory_while_a_voluntarily_hidden_thought_remains_unmanifested[where first=first and second=second and glory=glory and secret=secret, OF assms] assms(2) by blast

lemma an_address_to_another_need_not_use_a_bodily_member_if_the_division_by_recipient_and_the_division_by_medium_are_independent:
  fixes reflection disclosure :: "'act"
    and toOther bodily :: "'act \<Rightarrow> bool"
  assumes "\<not> toOther reflection"
    "toOther disclosure"
    "\<not> bodily disclosure"
  shows "reflection \<noteq> disclosure \<and> (\<exists> a. toOther a \<and> \<not> bodily a) \<and> \<not> (\<forall> a. toOther a \<longrightarrow> bodily a)"
  using assms by metis

lemma the_need_to_engage_attention_excludes_angelic_speech_only_if_every_effective_prompt_is_sensible:
  fixes sensed effective intellectual :: "'cue \<Rightarrow> bool"
  assumes "\<forall> c. effective c \<longrightarrow> sensed c"
    "\<forall> c. intellectual c \<longrightarrow> \<not> sensed c"
  shows "(\<forall> c. intellectual c \<longrightarrow> \<not> effective c) \<and> \<not> (\<exists> c. intellectual c \<and> effective c)"
  using assms by blast

lemma pauls_conditional_about_angelic_tongues_does_not_assign_that_gift_to_the_speaker_or_make_it_sufficient_for_charity:
  fixes paul gifted :: "'speaker"
    and charity sounding :: "'speaker \<Rightarrow> bool"
  assumes "paul \<noteq> gifted"
    "charity paul"
    "\<not> charity gifted"
    "sounding gifted"
  shows "(\<exists> tongues. tongues paul \<and> tongues gifted \<and> (\<forall> p. tongues p \<longrightarrow> \<not> charity p \<longrightarrow> sounding p)) \<and> (\<exists> tongues. \<not> tongues paul \<and> tongues gifted \<and> (\<forall> p. tongues p \<longrightarrow> \<not> charity p \<longrightarrow> sounding p))"
  proof -
  have first: "\<exists>t. t paul \<and> t gifted \<and> (\<forall>p. t p \<longrightarrow> \<not> charity p \<longrightarrow> sounding p)" by (rule exI[where x="\<lambda>p. p=paul \<or> p=gifted"]) (use assms in auto)
  have second: "\<exists>t. \<not> t paul \<and> t gifted \<and> (\<forall>p. t p \<longrightarrow> \<not> charity p \<longrightarrow> sounding p)" by (rule exI[where x="\<lambda>p. p=gifted"]) (use assms in auto)
  show ?thesis using first second by blast
qed

lemma a_habitually_known_truth_can_be_considered_without_yet_being_addressed_to_another_and_then_become_speech_by_a_further_act:
  fixes speaker hearer :: "'angel"
    and word :: "'concept"
    and privateTime publicTime :: "'time"
    and retains considers :: "'time \<Rightarrow> bool"
    and directs reveals utters :: "'time \<Rightarrow> 'angel \<Rightarrow> 'angel \<Rightarrow> 'concept \<Rightarrow> bool"
  assumes "retains privateTime \<and> considers privateTime \<and> retains publicTime \<and> considers publicTime"
    "\<not> directs privateTime speaker hearer word"
    "directs publicTime speaker hearer word"
    "\<forall> x y w. directs publicTime x y w \<longrightarrow> reveals publicTime x y w"
    "\<forall> x y w. reveals publicTime x y w \<longrightarrow> utters publicTime x y w"
  shows "privateTime \<noteq> publicTime \<and> utters publicTime speaker hearer word \<and> \<not> (\<forall> t. retains t \<and> considers t \<longrightarrow> directs t speaker hearer word)"
  using willing_to_manifest_an_inner_word_constitutes_angelic_speech[where speaker=speaker and hearer=hearer and word=word and addresses="directs publicTime" and manifests="reveals publicTime" and speaks="utters publicTime", OF assms(3-5)] assms(1-3) by metis

lemma an_intellectual_sign_can_express_a_concept_in_the_earlier_commentary_without_becoming_a_bodily_signal_in_the_summa:
  fixes intelligible audible manifests :: "'sign \<Rightarrow> bool"
    and token :: "'sign"
  assumes "intelligible token \<and> manifests token"
    "\<not> audible token"
  shows "(\<exists> s. intelligible s \<and> manifests s \<and> \<not> audible s) \<and> \<not> (\<forall> s. manifests s \<longrightarrow> audible s)"
  using assms by blast

lemma removing_the_wall_of_flesh_does_not_remove_voluntary_secrecy_and_intending_human_disclosure_does_not_replace_a_sensible_sign:
  fixes human willingAngel silentAngel :: "'case"
    and intends obstructed heard :: "'case \<Rightarrow> bool"
  assumes "intends human \<and> obstructed human"
    "intends willingAngel \<and> \<not> obstructed willingAngel"
    "\<not> intends silentAngel \<and> \<not> obstructed silentAngel"
    "\<forall> c. heard c \<longleftrightarrow> intends c \<and> \<not> obstructed c"
  shows "(\<not> heard human \<and> heard willingAngel \<and> \<not> heard silentAngel) \<and> \<not> (\<forall> c. \<not> obstructed c \<longrightarrow> heard c)"
  using assms by blast

lemma calling_the_power_of_disclosure_a_tongue_requires_no_angels_possession_of_a_bodily_tongue:
  fixes embodied angel :: "'agent"
    and hasOrgan expresses canAddress :: "'agent \<Rightarrow> bool"
  assumes "hasOrgan embodied \<and> expresses embodied"
    "expresses angel \<and> \<not> hasOrgan angel"
    "\<forall> x. expresses x \<longrightarrow> canAddress x"
  shows "(canAddress embodied \<and> canAddress angel) \<and> \<not> (\<forall> x. canAddress x \<longrightarrow> hasOrgan x)"
  using assms by blast

lemma an_intelligible_prompt_to_attention_can_explain_speech_in_states_where_the_word_is_not_seen:
  fixes blessed fallen :: "'state"
    and seesWord receivesCue attentive :: "'state \<Rightarrow> bool"
  assumes "seesWord blessed"
    "\<not> seesWord fallen"
    "receivesCue fallen"
    "\<forall> s. receivesCue s \<longrightarrow> attentive s"
  shows "blessed \<noteq> fallen \<and> attentive fallen \<and> \<not> (\<forall> s. attentive s \<longrightarrow> seesWord s)"
  using assms by metis

lemma a_direction_of_attention_can_belong_to_the_addressed_concept_itself_without_a_second_special_signal:
  fixes address :: "'signal"
    and directed prompts :: "'signal \<Rightarrow> bool"
  assumes "directed address"
    "\<forall> s. directed s \<longrightarrow> prompts s"
    "\<forall> s. prompts s \<longrightarrow> s = address"
  shows "prompts address \<and> \<not> (\<exists> s. prompts s \<and> s \<noteq> address) \<and> (\<forall> s. directed s \<longrightarrow> s = address)"
  using assms by blast

end
