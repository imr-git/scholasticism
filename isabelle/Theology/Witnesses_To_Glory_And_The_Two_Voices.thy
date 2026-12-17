theory Witnesses_To_Glory_And_The_Two_Voices
  imports A_Visible_End_And_The_Mode_Of_Glorious_Brightness
begin

lemma angelic_witnesses_are_required_only_if_prior_experience_of_the_full_promised_glory_is_necessary_for_every_witness:
  fixes disciple :: "'p"
    and priorExperience mayWitness :: "'p \<Rightarrow> bool"
  assumes "\<not> priorExperience disciple"
    "\<forall> p. mayWitness p \<longrightarrow> priorExperience p"
  shows "\<not> mayWitness disciple"
  using assms by blast

lemma the_appropriateness_of_human_witnesses_can_follow_from_the_bodily_good_promised_to_them:
  fixes disciple :: "'p"
    and addressed seesPreview apt priorExperience :: "'p \<Rightarrow> bool"
  assumes "addressed disciple \<and> seesPreview disciple"
    "\<forall> p. addressed p \<longrightarrow> seesPreview p \<longrightarrow> apt p"
    "\<not> priorExperience disciple"
  shows "(apt disciple \<and> \<not> priorExperience disciple) \<and> \<not> (\<forall> p. apt p \<longrightarrow> priorExperience p)"
  using assms by blast

lemma the_glosss_proposed_angelic_representation_would_exclude_personal_witness_by_moses_and_elijah_if_they_were_absent:
  fixes moses elijah :: "'p"
    and personallyPresent personalWitness :: "'p \<Rightarrow> bool"
  assumes "\<not> personallyPresent moses \<and> \<not> personallyPresent elijah"
    "\<forall> p. personalWitness p \<longrightarrow> personallyPresent p"
  shows "\<not> personalWitness moses \<and> \<not> personalWitness elijah"
  using assms by blast

lemma two_personally_present_witnesses_can_appear_through_different_bodily_modes:
  fixes moses elijah :: "'p"
    and personallyPresent inOwnBody :: "'p \<Rightarrow> bool"
  assumes "personallyPresent moses \<and> \<not> inOwnBody moses"
    "personallyPresent elijah \<and> inOwnBody elijah"
  shows "(personallyPresent moses \<and> personallyPresent elijah) \<and> \<not> (\<forall> p. personallyPresent p \<longrightarrow> inOwnBody p)"
  using assms by blast

lemma the_testimony_of_all_prophets_requires_their_presence_on_the_mountain_only_if_all_must_testify_there_in_person:
  fixes prophet :: "'p"
    and testifies present :: "'p \<Rightarrow> bool"
  assumes "testifies prophet"
    "\<forall> p. testifies p \<longrightarrow> present p"
  shows "present prophet"
  using assms by blast

lemma moses_and_elijah_together_can_represent_law_and_prophets_and_also_contrast_the_dead_with_the_living:
  fixes moses elijah :: "'p"
    and present law prophets dead living :: "'p \<Rightarrow> bool"
  assumes "present moses \<and> law moses \<and> dead moses"
    "present elijah \<and> prophets elijah \<and> living elijah"
  shows "(\<exists> p. present p \<and> law p \<and> dead p) \<and> (\<exists> p. present p \<and> prophets p \<and> living p)"
  using assms by blast

lemma the_universal_scope_of_the_promise_requires_every_disciples_immediate_presence_only_given_an_extra_condition_on_instruction:
  fixes other :: "'p"
    and promised mustAttend :: "'p \<Rightarrow> bool"
  assumes "promised other"
    "\<forall> p. promised p \<longrightarrow> mustAttend p"
  shows "mustAttend other"
  using assms by blast

lemma selected_witnesses_can_carry_the_mountains_testimony_to_later_hearers_without_immediate_publication:
  fixes three others teaching :: "'e"
    and instructed transmits :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and immediatePublication :: "'e \<Rightarrow> bool"
  assumes "instructed teaching three"
    "transmits three others"
    "\<not> immediatePublication teaching"
  shows "(\<exists> p. instructed teaching p \<and> transmits p others) \<and> \<not> immediatePublication teaching"
proof -
  have route: "\<exists> p. instructed teaching p \<and> transmits p others" by (rule limited_initial_instruction_can_serve_an_intention_of_public_disclosure[where disciples=three and crowd=others and teaching=teaching and initiallyTaught=instructed and transmitsTo=transmits, OF assms(1,2)])
  with assms(3) show ?thesis by blast
qed

lemma a_single_eternal_utterance_forbids_two_temporal_voices_only_if_every_sensible_voice_is_the_eternal_generation:
  fixes jordan mountain :: "'e"
    and testifies :: "'e \<Rightarrow> bool"
  assumes "testifies jordan"
    "jordan \<noteq> mountain"
    "\<forall> s t. testifies s \<longrightarrow> testifies t \<longrightarrow> s = t"
  shows "\<not> testifies mountain"
  using assms by blast

lemma two_occasions_can_share_the_content_of_the_fathers_testimony_and_differ_in_the_good_the_testimony_signifies:
  fixes jordan mountain :: "'e"
    and content :: "'e \<Rightarrow> 'c"
    and aim :: "'e \<Rightarrow> 'a"
  assumes "content jordan = content mountain"
    "aim jordan \<noteq> aim mountain"
  shows "(content jordan = content mountain \<and> aim jordan \<noteq> aim mountain) \<and> jordan \<noteq> mountain"
  using assms by auto

lemma absence_of_the_dove_excludes_a_second_trinitarian_manifestation_only_if_it_requires_the_same_sensible_form:
  fixes mountain :: "'e"
    and hasDove fittingVoice :: "'e \<Rightarrow> bool"
  assumes "\<not> hasDove mountain"
    "\<forall> e. fittingVoice e \<longrightarrow> hasDove e"
  shows "\<not> fittingVoice mountain"
  using assms by blast

lemma the_dove_and_the_bright_cloud_can_signify_the_same_spirit_by_forms_suited_to_different_gifts:
  fixes jordan mountain :: "'e"
    and source :: "'e \<Rightarrow> 'p"
    and form :: "'e \<Rightarrow> 's"
    and dove cloud :: "'s"
    and manifestsTrinity :: "'e \<Rightarrow> bool"
  assumes "source jordan = source mountain"
    "form jordan = dove"
    "form mountain = cloud"
    "dove \<noteq> cloud"
    "manifestsTrinity jordan \<and> manifestsTrinity mountain"
  shows "(source jordan = source mountain \<and> form jordan \<noteq> form mountain) \<and> (manifestsTrinity jordan \<and> manifestsTrinity mountain)"
proof -
  have distinction: "(source jordan = source mountain \<and> form jordan \<noteq> form mountain) \<and> \<not> (\<forall> x y. source x = source y \<longrightarrow> form x = form y)" by (rule dove_and_fire_can_signify_different_effects_of_one_spirit_on_different_occasions[where jordan=jordan and pentecost=mountain and source=source and form=form and dove=dove and fire=cloud, OF assms(1-4)])
  with assms(5) show ?thesis by blast
qed

lemma the_absence_of_a_command_to_listen_at_baptism_excludes_it_on_the_mountain_only_if_the_two_testimonies_have_identical_additions:
  fixes jordan mountain :: "'e"
    and bidsListen :: "'e \<Rightarrow> bool"
  assumes "\<not> bidsListen jordan"
    "bidsListen mountain \<longrightarrow> bidsListen jordan"
  shows "\<not> bidsListen mountain"
  using assms by blast

lemma a_promised_good_can_make_listening_appropriate_whereas_an_earlier_gift_is_already_communicated_in_act:
  fixes baptism mountain :: "'e"
    and confersGrace promisesGlory bidsListen :: "'e \<Rightarrow> bool"
  assumes "confersGrace baptism"
    "promisesGlory mountain"
    "\<forall> e. promisesGlory e \<longrightarrow> bidsListen e"
  shows "confersGrace baptism \<and> bidsListen mountain"
  using assms by blast

lemma the_disciples_fear_would_rule_out_the_testimony_if_every_fear_showed_a_total_incapacity_for_what_was_said:
  fixes particular :: "'e"
    and frightens canBear apt :: "'e \<Rightarrow> bool"
  assumes "frightens particular"
    "\<forall> e. frightens e \<longrightarrow> \<not> canBear e"
    "\<forall> e. apt e \<longrightarrow> canBear e"
  shows "\<not> apt particular"
  using assms by blast

lemma fear_at_the_excess_of_glory_and_subsequent_reassurance_can_belong_to_the_same_disciples:
  fixes witness :: "'p"
    and hearing renewed :: "'t"
    and afraid strengthened :: "'p \<Rightarrow> 't \<Rightarrow> bool"
  assumes "afraid witness hearing \<and> \<not> strengthened witness hearing"
    "strengthened witness renewed"
  shows "(afraid witness hearing \<and> strengthened witness renewed) \<and> hearing \<noteq> renewed"
  using assms by auto

end
