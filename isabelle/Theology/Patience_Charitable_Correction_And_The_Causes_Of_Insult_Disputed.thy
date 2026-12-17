theory Patience_Charitable_Correction_And_The_Causes_Of_Insult_Disputed
  imports Signs_Of_Dishonor_And_The_Aims_Of_Rebuke_Disputed
begin

lemma the_objections_reason_to_answer_is_the_risk_of_encouraging_further_injury:
  fixes silenceEncouragesWrong reasonToAnswer :: "'c \<Rightarrow> bool"
    and occasion :: "'c"
  assumes "silenceEncouragesWrong occasion"
    "\<forall> c. silenceEncouragesWrong c \<longrightarrow> reasonToAnswer c"
  shows "reasonToAnswer occasion"
  using assms by blast

lemma the_appeal_to_love_of_self_presupposes_a_transfer_from_defending_anothers_honor_to_ones_own_case:
  fixes oughtRespondFor :: "'p \<Rightarrow> bool"
    and self neighbor :: "'p"
  assumes "oughtRespondFor neighbor"
    "oughtRespondFor neighbor \<longrightarrow> oughtRespondFor self"
  shows "oughtRespondFor self"
  using assms by blast

lemma the_objection_from_chrysostom_relies_on_describing_the_silence_as_private_vengeance:
  fixes vengeful lawful :: "'a \<Rightarrow> bool"
    and silence :: "'a"
  assumes "vengeful silence"
    "\<forall> a. lawful a \<longrightarrow> \<not> vengeful a"
  shows "\<not> lawful silence"
  using assms by blast

lemma the_psalm_offers_a_case_of_bearing_an_insult_without_speaking_in_return:
  fixes boreInsult answered :: "'a \<Rightarrow> bool"
    and psalmistsResponse :: "'a"
  assumes "boreInsult psalmistsResponse"
    "\<not> answered psalmistsResponse"
  shows "\<exists> a. boreInsult a \<and> \<not> answered a"
  using assms by blast

lemma a_restrained_reply_for_the_speakers_good_can_be_consistent_with_a_disposition_of_patience:
  fixes preparedToForgo :: "'p \<Rightarrow> bool"
    and forgoesIn :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person :: "'p"
    and occasion :: "'a"
  assumes "preparedToForgo person"
    "\<not> forgoesIn person occasion"
  shows "\<not> (\<forall> p. preparedToForgo p \<longrightarrow> (\<forall> a. forgoesIn p a))"
  using assms by (rule a_standing_disposition_of_nonretaliation_and_an_outward_case_are_distinct_objects_of_a_precept)

lemma the_risk_of_self_regard_differs_when_one_defends_ones_own_honor_and_when_one_acts_for_another:
  fixes riskOfSelfRegard :: "'a \<Rightarrow> nat"
    and defendingOther defendingSelf :: "'a"
  assumes "riskOfSelfRegard defendingOther < riskOfSelfRegard defendingSelf"
  shows "defendingOther \<noteq> defendingSelf"
  using assms by auto

lemma the_same_outward_silence_can_be_intended_to_inflame_anger_or_to_let_it_subside:
  "\<exists>(silent :: bool \<Rightarrow> bool) (vengeful :: bool \<Rightarrow> bool).
   (\<forall>a. silent a) \<and> (\<exists>a. silent a \<and> vengeful a) \<and> (\<exists>a. silent a \<and> \<not> vengeful a)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>a. a = True"], auto)

lemma a_connection_with_pride_in_proverbs_does_not_exclude_a_distinct_anger_related_cause:
  fixes cause :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and pride anger :: "'v"
    and insult :: "'a"
  assumes "pride \<noteq> anger"
    "cause pride insult"
    "\<forall> x y. cause x insult \<longrightarrow> cause y insult \<longrightarrow> x = y"
  shows "\<not> cause anger insult"
  using assms by blast

lemma the_distinction_between_wisdom_and_meekness_does_not_imply_that_two_vices_cannot_contribute_to_one_act:
  fixes cause :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and folly anger :: "'v"
    and insult :: "'a"
  assumes "cause folly insult"
    "\<forall> a. cause folly a \<longrightarrow> \<not> cause anger a"
  shows "\<not> cause anger insult"
  using assms by blast

lemma the_comparative_gravity_objection_assumes_that_a_cause_cannot_be_attached_to_a_less_culpable_instance:
  fixes lessCulpable dueToAnger :: "'a \<Rightarrow> bool"
    and remark :: "'a"
  assumes "lessCulpable remark"
    "\<forall> a. lessCulpable a \<longrightarrow> \<not> dueToAnger a"
  shows "\<not> dueToAnger remark"
  using assms by blast

lemma gregory_attributes_insulting_speech_to_anger_through_its_characteristic_end:
  fixes anger retaliationAim hurtfulSpeech :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "anger act"
    "\<forall> a. anger a \<longrightarrow> retaliationAim a"
    "hurtfulSpeech act"
  shows "retaliationAim act \<and> hurtfulSpeech act"
  using assms by (rule the_desire_for_retaliation_can_motivate_dishonoring_speech)

lemma pride_can_dispose_someone_through_contempt_even_when_retaliation_is_the_nearer_end:
  fixes proud proneToContempt disposedToInsult :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "proud person"
    "\<forall> p. proud p \<longrightarrow> proneToContempt p"
    "\<forall> p. proneToContempt p \<longrightarrow> disposedToInsult p"
  shows "disposedToInsult person"
  using assms by blast

lemma a_defect_in_attending_to_reason_can_be_shared_by_anger_and_folly:
  fixes imperfectAttention :: "'s \<Rightarrow> bool"
    and anger folly :: "'s"
  assumes "anger \<noteq> folly"
    "imperfectAttention anger"
    "imperfectAttention folly"
  shows "\<exists> x y. x \<noteq> y \<and> imperfectAttention x \<and> imperfectAttention y"
  using assms by blast

lemma wanting_an_injury_to_be_manifest_distinguishes_anger_from_a_hatred_indifferent_to_that_manifestation:
  fixes wantsManifestOffense :: "'s \<Rightarrow> bool"
    and anger hatredCase :: "'s"
  assumes "wantsManifestOffense anger"
    "\<not> wantsManifestOffense hatredCase"
  shows "anger \<noteq> hatredCase"
  using assms by metis

end
