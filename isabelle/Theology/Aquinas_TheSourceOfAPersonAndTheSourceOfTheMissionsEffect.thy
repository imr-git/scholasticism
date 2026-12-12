theory Aquinas_TheSourceOfAPersonAndTheSourceOfTheMissionsEffect
  imports Aquinas_TheDoveTheFireAndThePurposeOfAVisibleSign
begin

lemma the_fathers_having_no_sender_or_source_does_not_alone_make_every_sender_the_source_of_the_one_sent:
  fixes father son spirit :: "'person"
    and sends sourceOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "(\<forall> p. \<not> sends p father) \<and> (\<forall> p. \<not> sourceOf p father)"
    "sourceOf father son \<and> sends spirit son \<and> \<not> sourceOf spirit son"
  shows "((\<forall> p. \<not> sends p father) \<and> (\<forall> p. \<not> sourceOf p father)) \<and> (sourceOf father son \<and> \<not> (\<forall> p q. sends p q \<longrightarrow> sourceOf p q))"
  using assms by blast

lemma grounding_the_senders_authority_in_the_origin_of_the_person_delivers_the_restricted_sense_of_sending:
  fixes sendsByOrigin authority sourceOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p q. sendsByOrigin p q \<longrightarrow> authority p q"
    "\<forall> p q. authority p q \<longrightarrow> sourceOf p q"
  shows "(\<forall> p q. sendsByOrigin p q \<longrightarrow> sourceOf p q) \<and> (\<forall> p q. \<not> sourceOf p q \<longrightarrow> \<not> sendsByOrigin p q)"
  using assms by blast

lemma absence_of_origination_would_license_human_giving_only_if_it_were_the_sole_remaining_condition:
  fixes spirit apostle :: "'person"
    and nonSource gives prays :: "'person \<Rightarrow> bool"
  assumes "nonSource spirit \<and> nonSource apostle"
    "prays apostle \<and> \<not> gives apostle"
    "gives spirit"
  shows "(gives spirit \<and> prays apostle \<and> \<not> gives apostle) \<and> \<not> (\<forall> p. nonSource p \<longrightarrow> gives p)"
  using assms by blast

lemma isaiahs_christological_speaker_supplies_a_sender_who_is_not_the_sons_personal_source:
  fixes son spirit isaiah :: "'person"
    and christReading prophetReading :: "'kind"
    and speaker :: "'kind \<Rightarrow> 'person"
    and sends sourceOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "speaker christReading = son \<and> speaker prophetReading = isaiah"
    "isaiah \<noteq> son"
    "sends spirit (speaker christReading)"
    "\<not> sourceOf spirit son"
  shows "(sends spirit son \<and> \<not> (\<forall> p q. sends p q \<longrightarrow> sourceOf p q)) \<and> speaker prophetReading \<noteq> son"
  using assms by metis

lemma the_restricted_account_reads_the_spirits_sending_with_reference_to_christs_human_preaching:
  fixes son spirit :: "'person"
    and human divine :: "'kind"
    and commissioned :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and sourceOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "commissioned spirit son human"
    "\<not> sourceOf spirit son"
    "\<forall> p q. commissioned p q divine \<longrightarrow> sourceOf p q"
  shows "(commissioned spirit son human \<and> \<not> commissioned spirit son divine) \<and> human \<noteq> divine"
  using assms by metis

lemma the_son_and_spirit_can_share_the_temporal_effect_that_constitutes_the_sons_mission_without_begetting_the_son:
  fixes father son spirit :: "'person"
    and formsHumanity sendsSon originatesSon :: "'person \<Rightarrow> bool"
  assumes "formsHumanity spirit \<and> formsHumanity son"
    "\<forall> p. formsHumanity p \<longrightarrow> sendsSon p"
    "originatesSon father \<and> \<not> originatesSon son \<and> \<not> originatesSon spirit"
  shows "(sendsSon spirit \<and> sendsSon son) \<and> (originatesSon father \<and> \<not> (\<forall> p. sendsSon p \<longrightarrow> originatesSon p))"
  using cooperation_in_forming_the_humanity_entails_cooperation_in_this_sending[where spirit=spirit and son=son and formsHumanity=formsHumanity and sendsSon=sendsSon, OF _ _ assms(2)] assms by blast

lemma the_spirits_giving_of_himself_as_an_external_work_does_not_require_spiration_from_himself:
  fixes father son spirit :: "'person"
    and giving :: "'kind"
    and performs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and givenByWork :: "'kind \<Rightarrow> 'person"
    and sourceOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "performs father giving \<and> performs son giving"
    "\<forall> w. performs father w \<longrightarrow> performs son w \<longrightarrow> performs spirit w"
    "givenByWork giving = spirit"
    "sourceOf father spirit \<and> sourceOf son spirit \<and> \<not> sourceOf spirit spirit"
  shows "(\<exists> w. performs spirit w \<and> givenByWork w = spirit) \<and> (sourceOf father spirit \<and> sourceOf son spirit \<and> \<not> sourceOf spirit spirit)"
  using the_spirits_self_giving_follows_from_the_common_external_operation[where father=father and son=son and spirit=spirit and giving=giving and performs=performs and givenByWork=givenByWork, OF assms(1,2,3)] assms(4) by blast

lemma a_minister_can_pray_for_the_gift_without_being_the_principal_cause_of_grace:
  fixes disciple :: "'person"
    and prays imposesHands principalCause givesAsPrincipal :: "'person \<Rightarrow> bool"
  assumes "prays disciple \<and> imposesHands disciple"
    "\<not> principalCause disciple"
    "\<forall> p. givesAsPrincipal p \<longrightarrow> principalCause p"
  shows "(prays disciple \<and> imposesHands disciple \<and> \<not> givesAsPrincipal disciple) \<and> \<not> (\<forall> p. imposesHands p \<longrightarrow> givesAsPrincipal p)"
  using assms by blast

end
