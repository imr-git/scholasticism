theory Who_Can_Petition_And_What_The_Saints_Can_Ask_Disputed
  imports The_Seven_Petitions_And_Lukes_Shorter_Form_Disputed
begin

lemma the_objection_from_divine_reception_needs_receiving_to_entail_praying_under_the_same_description:
  fixes receives prays :: "'p \<Rightarrow> bool"
    and son spirit :: "'p"
  assumes "receives son"
    "receives spirit"
    "\<forall> p. receives p \<longrightarrow> prays p"
  shows "prays son \<and> prays spirit"
  using assms by blast

lemma the_angels_in_the_psalm_challenge_an_exclusively_discursive_sense_of_rational:
  fixes prays discursiveCreature :: "'p \<Rightarrow> bool"
    and angel :: "'p"
  assumes "prays angel"
    "\<not> discursiveCreature angel"
  shows "\<not> (\<forall> p. prays p \<longrightarrow> discursiveCreature p)"
  using assms by blast

lemma the_psalms_ravens_would_be_strict_petitioners_only_if_every_invocation_in_its_language_were_strict_prayer:
  fixes describedAsCalling strictPetitioner rational :: "'p \<Rightarrow> bool"
    and raven :: "'p"
  assumes "describedAsCalling raven"
    "\<forall> p. describedAsCalling p \<longrightarrow> strictPetitioner p"
    "\<not> rational raven"
  shows "strictPetitioner raven \<and> \<not> rational raven"
  using assms by blast

lemma the_assignment_of_prayer_to_reason_requires_a_rational_agent_for_a_strict_act_of_prayer:
  fixes makesPetition exercisesReason rational :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. makesPetition p \<longrightarrow> exercisesReason p"
    "\<forall> p. exercisesReason p \<longrightarrow> rational p"
  shows "\<forall> p. makesPetition p \<longrightarrow> rational p"
  using assms by blast

lemma the_sons_asking_in_john_can_be_attributed_to_the_assumed_nature_while_the_spirits_intercession_is_causal:
  fixes asksAccordingTo :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and causesToAsk :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and humanity divinity :: "'n"
    and son spirit faithful :: "'p"
  assumes "asksAccordingTo son humanity"
    "\<not> asksAccordingTo son divinity"
    "causesToAsk spirit faithful"
  shows "(\<exists> n. asksAccordingTo son n \<and> n \<noteq> divinity) \<and> causesToAsk spirit faithful"
  using assms by metis

lemma an_angel_can_fall_under_the_inclusive_sense_of_rational_without_discursive_inference:
  fixes intellectual rationalBroad discursive :: "'p \<Rightarrow> bool"
    and angel :: "'p"
  assumes "intellectual angel"
    "\<forall> p. intellectual p \<longrightarrow> rationalBroad p"
    "\<not> discursive angel"
  shows "rationalBroad angel \<and> \<not> discursive angel"
  using assms by blast

lemma the_ravens_natural_desire_can_ground_the_figurative_call_without_a_deliberate_request:
  fixes naturalDesire saidToCall deliberates makesStrictPrayer :: "'p \<Rightarrow> bool"
    and raven :: "'p"
  assumes "naturalDesire raven"
    "\<forall> p. naturalDesire p \<longrightarrow> saidToCall p"
    "\<forall> p. makesStrictPrayer p \<longrightarrow> deliberates p"
    "\<not> deliberates raven"
  shows "saidToCall raven \<and> \<not> makesStrictPrayer raven"
  using assms by blast

lemma the_objection_from_the_saints_reaching_their_end_assumes_intercession_requires_new_personal_merit:
  fixes canMeritForSelf mayIntercede :: "'p \<Rightarrow> bool"
    and saint :: "'p"
  assumes "\<not> canMeritForSelf saint"
    "\<forall> p. mayIntercede p \<longrightarrow> canMeritForSelf p"
  shows "\<not> mayIntercede saint"
  using assms by blast

lemma the_futility_objection_requires_an_ordained_effect_to_exclude_an_ordained_prayer:
  fixes willedByGod petitionCanServe :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "willedByGod good"
    "\<forall> g. willedByGod g \<longrightarrow> \<not> petitionCanServe g"
  shows "\<not> petitionCanServe good"
  using assms by blast

lemma the_comparison_with_purgatory_treats_impeccability_as_sufficient_to_identify_the_two_states:
  fixes impeccable intercedes :: "'p \<Rightarrow> bool"
    and blessed undergoingPurgation :: "'p"
  assumes "impeccable blessed"
    "impeccable undergoingPurgation"
    "\<forall> p q. impeccable p \<longrightarrow> impeccable q \<longrightarrow> (intercedes p \<longleftrightarrow> intercedes q)"
    "\<not> intercedes undergoingPurgation"
  shows "\<not> intercedes blessed"
  using assms by blast

lemma a_ranking_of_intercessors_excludes_petitions_to_a_lesser_saint_only_under_a_maximizing_requirement:
  fixes hasMaximalRank permittedAddressee :: "'p \<Rightarrow> bool"
    and lesserSaint :: "'p"
  assumes "\<not> hasMaximalRank lesserSaint"
    "\<forall> p. permittedAddressee p \<longrightarrow> hasMaximalRank p"
  shows "\<not> permittedAddressee lesserSaint"
  using assms by blast

lemma the_objection_about_peters_name_requires_a_name_to_refer_only_under_the_description_of_the_present_agent:
  fixes calledPeterInPrayer :: "'p \<Rightarrow> bool"
    and separatedSoul wholePerson :: "'p"
  assumes "separatedSoul \<noteq> wholePerson"
    "\<forall> p. calledPeterInPrayer p \<longrightarrow> p = wholePerson"
  shows "\<not> calledPeterInPrayer separatedSoul"
  using assms by blast

lemma the_passage_in_second_maccabees_identifies_jeremiah_as_one_praying_for_the_people:
  fixes isProphet praysForPeople :: "'p \<Rightarrow> bool"
    and jeremiah :: "'p"
  assumes "isProphet jeremiah"
    "praysForPeople jeremiah"
  shows "\<exists> p. isProphet p \<and> praysForPeople p"
  using assms by blast

lemma the_saints_can_have_a_remaining_object_of_petition_while_already_enjoying_beatitude:
  fixes awaits :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and saint pilgrim :: "'p"
    and bodilyGlory consummation :: "'g"
  assumes "awaits saint bodilyGlory"
    "awaits pilgrim consummation"
  shows "(\<exists> g. awaits saint g) \<and> (\<exists> g. awaits pilgrim g)"
  using assms by blast

lemma the_saints_prayer_can_be_one_of_the_means_through_which_an_unchanged_divine_will_is_fulfilled:
  fixes arranges :: "'d \<Rightarrow> 'c \<Rightarrow> 'g \<Rightarrow> bool"
    and occurs :: "'c \<Rightarrow> bool"
    and obtained :: "'g \<Rightarrow> bool"
    and before after :: "'d"
    and intercession :: "'c"
    and gift :: "'g"
  assumes "arranges before intercession gift"
    "before = after"
    "occurs intercession"
    "\<forall> d c g. arranges d c g \<longrightarrow> occurs c \<longrightarrow> obtained g"
  shows "arranges after intercession gift \<and> obtained gift"
  using assms by (rule a_stable_providential_order_can_include_petition_among_its_causes)

lemma superiority_in_impeccability_and_need_of_assistance_can_belong_to_the_same_person_under_different_respects:
  fixes impeccable undergoingPurification needsPrayers :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "impeccable person"
    "undergoingPurification person"
    "\<forall> p. undergoingPurification p \<longrightarrow> needsPrayers p"
  shows "impeccable person \<and> needsPrayers person"
  using assms by blast

lemma the_devotion_of_the_person_asking_can_prevent_a_ranking_by_saintly_rank_alone:
  fixes saintlyRank efficacyOfInvocation :: "'p \<Rightarrow> nat"
    and lesser greater :: "'p"
  assumes "saintlyRank lesser < saintlyRank greater"
    "efficacyOfInvocation greater < efficacyOfInvocation lesser"
  shows "\<not> (\<forall> p q. saintlyRank p < saintlyRank q \<longrightarrow> efficacyOfInvocation p < efficacyOfInvocation q)"
  using assms by (meson less_asym)

lemma the_same_known_name_can_recall_the_living_person_and_express_hope_for_the_resurrection:
  fixes knownNameOf usedToInvoke anticipatesResurrectionOf :: "'n \<Rightarrow> 'p \<Rightarrow> bool"
    and nameOfPeter :: "'n"
    and peter :: "'p"
  assumes "knownNameOf nameOfPeter peter"
    "usedToInvoke nameOfPeter peter"
    "anticipatesResurrectionOf nameOfPeter peter"
  shows "\<exists> n. knownNameOf n peter \<and> usedToInvoke n peter \<and> anticipatesResurrectionOf n peter"
  using assms by blast

end
