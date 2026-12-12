theory Petition_Jurisdiction_And_The_Addressee_Disputed
  imports Change_Of_Matter_And_The_Limits_Of_Confirmation_Disputed Adjuration_And_Authority
begin

lemma origens_objection_transfers_a_reading_of_the_gospel_about_oaths_to_adjuration:
  fixes permissibleOath permissibleAdjuration :: "'a \<Rightarrow> bool"
    and highPriestsDemand :: "'a"
  assumes "\<not> permissibleOath highPriestsDemand"
    "\<forall> a. permissibleAdjuration a \<longrightarrow> permissibleOath a"
  shows "\<not> permissibleAdjuration highPriestsDemand"
  using assms by blast

lemma the_objection_from_compulsion_requires_treating_every_adjuration_as_an_imposition_on_an_unwilling_person:
  fixes adjuration compelsWithoutTitle lawful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. adjuration a \<longrightarrow> compelsWithoutTitle a"
    "\<forall> a. compelsWithoutTitle a \<longrightarrow> \<not> lawful a"
  shows "\<not> (\<exists> a. adjuration a \<and> lawful a)"
  using assms by blast

lemma equating_adjuration_with_imposition_of_an_oath_transfers_the_jurisdictional_requirement_to_every_speaker:
  fixes mayAdjure mayRequireOath holdsJurisdiction :: "'p \<Rightarrow> bool"
    and petitioner :: "'p"
  assumes "\<not> holdsJurisdiction petitioner"
    "\<forall> p. mayAdjure p \<longrightarrow> mayRequireOath p"
    "\<forall> p. mayRequireOath p \<longrightarrow> holdsJurisdiction p"
  shows "\<not> mayAdjure petitioner"
  using assms by blast

lemma pauls_appeal_by_the_mercies_of_god_supplies_a_petition_invoking_something_sacred:
  fixes invokesSacred permitted imposesOath :: "'a \<Rightarrow> bool"
    and paulsAppeal :: "'a"
  assumes "invokesSacred paulsAppeal"
    "permitted paulsAppeal"
    "\<not> imposesOath paulsAppeal"
  shows "\<exists> a. invokesSacred a \<and> permitted a \<and> \<not> imposesOath a"
  using assms by blast

lemma origens_example_of_the_high_priest_is_read_as_an_attempt_to_impose_necessity_without_jurisdiction:
  fixes subjectToSpeaker liableToCommand mayCompelByAdjuration :: "'p \<Rightarrow> bool"
    and addressee :: "'p"
  assumes "\<not> subjectToSpeaker addressee"
    "\<forall> p. liableToCommand p \<longrightarrow> subjectToSpeaker p"
    "\<forall> p. mayCompelByAdjuration p \<longrightarrow> liableToCommand p"
  shows "\<not> mayCompelByAdjuration addressee"
  using assms by (rule sacred_invocation_does_not_create_jurisdiction_over_another)

lemma an_argument_excluding_coercion_does_not_cover_a_petition_that_leaves_the_other_person_free:
  fixes petitions leavesFree imposesNecessity :: "'a \<Rightarrow> bool"
    and appeal :: "'a"
  assumes "petitions appeal"
    "leavesFree appeal"
    "\<forall> a. leavesFree a \<longrightarrow> \<not> imposesNecessity a"
  shows "\<exists> a. petitions a \<and> \<not> imposesNecessity a"
  using assms by blast

lemma a_petition_can_refer_to_eternal_divine_goodness_without_postulating_a_change_of_divine_will:
  fixes eternallyWilled bestowedInAnswer requiresChangeInWill :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "eternallyWilled gift"
    "bestowedInAnswer gift"
    "\<forall> g. eternallyWilled g \<longrightarrow> \<not> requiresChangeInWill g"
  shows "\<exists> g. bestowedInAnswer g \<and> \<not> requiresChangeInWill g"
  using assms by blast

lemma the_objection_from_origen_turns_on_the_scope_of_the_authority_it_claims_christ_gave:
  fixes authorizedByChrist permissibleInHisName :: "'a \<Rightarrow> bool"
    and proposedAppeal :: "'a"
  assumes "\<not> authorizedByChrist proposedAppeal"
    "\<forall> a. permissibleInHisName a \<longrightarrow> authorizedByChrist a"
  shows "\<not> permissibleInHisName proposedAppeal"
  using assms by blast

lemma an_illicit_instance_of_an_invocation_excludes_blanket_permission_for_its_entire_kind:
  fixes invocation permitted :: "'a \<Rightarrow> bool"
    and illicitAppeal :: "'a"
  assumes "invocation illicitAppeal"
    "\<not> permitted illicitAppeal"
  shows "\<not> (\<forall> a. invocation a \<longrightarrow> permitted a)"
  using assms by blast

lemma the_objection_from_first_corinthians_requires_every_address_to_establish_fellowship:
  fixes addressed establishesFellowship permitted :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. addressed a \<longrightarrow> establishesFellowship a"
    "\<forall> a. establishesFellowship a \<longrightarrow> \<not> permitted a"
  shows "\<forall> a. addressed a \<longrightarrow> \<not> permitted a"
  using assms by blast

lemma the_markan_text_supplies_a_limited_authorized_case_in_the_contrary_argument:
  fixes inDivineName fallsUnderGrant prohibited :: "'a \<Rightarrow> bool"
    and resistance :: "'a"
  assumes "inDivineName resistance"
    "fallsUnderGrant resistance"
    "\<forall> a. fallsUnderGrant a \<longrightarrow> \<not> prohibited a"
  shows "\<not> (\<forall> a. inDivineName a \<longrightarrow> prohibited a)"
  using assms by blast

lemma the_reply_reads_origens_prohibition_as_directed_to_soliciting_goodwill:
  fixes seeksGoodwill coveredByOrigen :: "'a \<Rightarrow> bool"
    and ordinaryResistance :: "'a"
  assumes "\<not> seeksGoodwill ordinaryResistance"
    "\<forall> a. coveredByOrigen a \<longrightarrow> seeksGoodwill a"
  shows "\<not> coveredByOrigen ordinaryResistance"
  using assms by blast

lemma a_truthful_utterance_is_insufficient_to_establish_the_authority_of_its_source:
  fixes utters :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and trueClaim :: "'s \<Rightarrow> bool"
    and mayTrustAsAuthority :: "'p \<Rightarrow> bool"
    and adversary :: "'p"
    and saying :: "'s"
  assumes "utters adversary saying"
    "trueClaim saying"
    "\<not> mayTrustAsAuthority adversary"
  shows "\<not> (\<forall> p s. utters p s \<longrightarrow> trueClaim s \<longrightarrow> mayTrustAsAuthority p)"
  using assms by blast

lemma rejecting_an_alliance_and_asking_for_one_have_opposite_relations_to_fellowship:
  fixes repelsHarm seeksAlliance allowedInOrdinaryCase :: "'a \<Rightarrow> bool"
    and resistance appeal :: "'a"
  assumes "repelsHarm resistance"
    "\<forall> a. repelsHarm a \<longrightarrow> allowedInOrdinaryCase a"
    "seeksAlliance appeal"
    "\<forall> a. seeksAlliance a \<longrightarrow> \<not> allowedInOrdinaryCase a"
  shows "allowedInOrdinaryCase resistance \<and> \<not> allowedInOrdinaryCase appeal"
  using assms by (rule resisting_an_adversary_and_asking_him_for_assistance_have_different_ends)

lemma a_direct_speech_act_addressed_only_to_a_nonunderstanding_thing_fails_the_condition_for_communication:
  fixes canUnderstand receivesIntelligibleAddress :: "'p \<Rightarrow> bool"
    and creature :: "'p"
  assumes "\<not> canUnderstand creature"
    "\<forall> p. receivesIntelligibleAddress p \<longrightarrow> canUnderstand p"
  shows "\<not> receivesIntelligibleAddress creature"
  using assms by blast

lemma the_analogy_with_swearing_excludes_address_to_a_creature_only_if_the_addressee_must_be_able_to_swear:
  fixes mayBeAddressed capableOfOath :: "'p \<Rightarrow> bool"
    and creature :: "'p"
  assumes "\<not> capableOfOath creature"
    "\<forall> p. mayBeAddressed p \<longrightarrow> capableOfOath p"
  shows "\<not> mayBeAddressed creature"
  using assms by blast

lemma the_objection_exhausts_two_modes_of_direct_address_by_excluding_each_in_its_own_way:
  fixes controlsOwnAct subjectToSpeaker canPetitionDirectly canCommandDirectly :: "'p \<Rightarrow> bool"
    and creature :: "'p"
  assumes "\<not> controlsOwnAct creature"
    "\<not> subjectToSpeaker creature"
    "\<forall> p. canPetitionDirectly p \<longrightarrow> controlsOwnAct p"
    "\<forall> p. canCommandDirectly p \<longrightarrow> subjectToSpeaker p"
  shows "\<not> (canPetitionDirectly creature \<or> canCommandDirectly creature)"
  using assms by blast

lemma the_hagiographical_counterexample_concerns_the_visible_thing_named_in_the_address:
  fixes namesCreature acceptedExample :: "'a \<Rightarrow> bool"
    and narrative :: "'a"
  assumes "namesCreature narrative"
    "acceptedExample narrative"
  shows "\<not> (\<forall> a. namesCreature a \<longrightarrow> \<not> acceptedExample a)"
  using assms by blast

end
