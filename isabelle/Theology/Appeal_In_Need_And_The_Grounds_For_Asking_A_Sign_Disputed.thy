theory Appeal_In_Need_And_The_Grounds_For_Asking_A_Sign_Disputed
  imports Warrant_For_A_Reported_Sign_And_The_Meaning_Of_Words_Disputed Testing_God
begin

lemma not_every_test_of_a_person_is_a_test_of_that_persons_power:
  fixes testsPerson triesPower :: "'a \<Rightarrow> bool"
    and inquiry :: "'a"
  assumes "testsPerson inquiry"
    "\<not> triesPower inquiry"
  shows "\<not> (\<forall> a. testsPerson a \<longrightarrow> triesPower a)"
  using assms by blast

lemma a_miracle_requested_for_a_good_reason_limits_a_definition_based_only_on_expecting_divine_power:
  fixes expectsDivineEffect gratuitousTrial :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "expectsDivineEffect prayer"
    "\<not> gratuitousTrial prayer"
  shows "\<not> (\<forall> a. expectsDivineEffect a \<longrightarrow> gratuitousTrial a)"
  using assms by blast

lemma examples_of_reliance_on_god_are_not_enough_to_make_every_omission_of_ordinary_aid_a_virtue:
  fixes reliesOnGod permissibleOmission :: "'a \<Rightarrow> bool"
    and preacher gratuitousOmission :: "'a"
  assumes "reliesOnGod preacher \<and> permissibleOmission preacher"
    "reliesOnGod gratuitousOmission"
    "\<not> permissibleOmission gratuitousOmission"
  shows "permissibleOmission preacher \<and> \<not> (\<forall> a. reliesOnGod a \<longrightarrow> permissibleOmission a)"
  using assms by blast

lemma augustines_example_of_christs_use_of_available_means_is_compatible_with_trust_in_god:
  fixes usesOrdinaryMeans trustsGod :: "'a \<Rightarrow> bool"
    and exampleOfChrist :: "'a"
  assumes "usesOrdinaryMeans exampleOfChrist"
    "trustsGod exampleOfChrist"
  shows "\<not> (\<forall> a. usesOrdinaryMeans a \<longrightarrow> \<not> trustsGod a)"
  using assms by blast

lemma the_object_of_a_practical_test_can_be_ability_knowledge_or_willingness_to_help:
  fixes testsWillingness testsAbility :: "'a \<Rightarrow> bool"
    and proposal :: "'a"
  assumes "testsWillingness proposal"
    "\<not> testsAbility proposal"
  shows "\<exists> a. testsWillingness a \<and> \<not> testsAbility a"
  using assms by blast

lemma an_appeal_in_genuine_need_falls_outside_the_gratuitous_trial_named_in_the_objection:
  fixes ordinaryMeansUnavailable hasGroundForReliance gratuitousTrial :: "'a \<Rightarrow> bool"
    and need :: "'a"
  assumes "ordinaryMeansUnavailable need"
    "\<forall> a. ordinaryMeansUnavailable a \<longrightarrow> hasGroundForReliance a"
    "\<forall> a. gratuitousTrial a \<longrightarrow> \<not> hasGroundForReliance a"
  shows "\<not> gratuitousTrial need"
  using assms by (rule reliance_in_genuine_need_differs_from_an_unnecessary_test)

lemma the_purpose_of_apostolic_work_and_gratuitously_abandoning_means_set_different_conditions_for_reliance:
  fixes leavesResource servesUrgentCalling gratuitouslyTests :: "'a \<Rightarrow> bool"
    and mission needlessAct :: "'a"
  assumes "leavesResource mission \<and> servesUrgentCalling mission"
    "leavesResource needlessAct \<and> gratuitouslyTests needlessAct"
    "\<forall> a. servesUrgentCalling a \<longrightarrow> \<not> gratuitouslyTests a"
  shows "(\<exists> a. leavesResource a \<and> \<not> gratuitouslyTests a) \<and> (\<exists> a. leavesResource a \<and> gratuitouslyTests a)"
  using assms by blast

lemma malachis_imperative_conflicts_with_a_universal_prohibition_only_if_both_uses_of_testing_have_the_same_object:
  fixes commanded makesTrial sinful :: "'a \<Rightarrow> bool"
    and payment :: "'a"
  assumes "commanded payment"
    "makesTrial payment"
    "\<forall> a. commanded a \<longrightarrow> \<not> sinful a"
  shows "\<not> (\<forall> a. makesTrial a \<longrightarrow> sinful a)"
  using assms by blast

lemma the_psalms_taste_and_pauls_proving_can_be_predicated_of_a_permitted_experience:
  fixes calledProving permissible :: "'a \<Rightarrow> bool"
    and experience :: "'a"
  assumes "calledProving experience"
    "permissible experience"
  shows "\<not> (\<forall> a. calledProving a \<longrightarrow> \<not> permissible a)"
  using assms by blast

lemma the_command_to_ahaz_distinguishes_an_authorized_sign_request_from_a_general_prohibition:
  fixes asksForSign commanded forbidden :: "'a \<Rightarrow> bool"
    and ahaz :: "'a"
  assumes "asksForSign ahaz"
    "commanded ahaz"
    "\<forall> a. commanded a \<longrightarrow> \<not> forbidden a"
  shows "\<not> (\<forall> a. asksForSign a \<longrightarrow> forbidden a)"
  using assms by blast

lemma the_prohibition_in_deuteronomy_applies_when_the_act_is_a_trial_of_divine_power:
  fixes testsGodInProhibitedSense permitted :: "'a \<Rightarrow> bool"
    and trial :: "'a"
  assumes "testsGodInProhibitedSense trial"
    "\<forall> a. testsGodInProhibitedSense a \<longrightarrow> \<not> permitted a"
  shows "\<not> permitted trial"
  using assms by blast

lemma malachis_tithe_can_discharge_an_existing_claim_before_any_subsequent_experience_of_benefit:
  fixes dueTithe anotherHasClaim followedByBenefit paidToTest :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "dueTithe good"
    "\<forall> g. dueTithe g \<longrightarrow> anotherHasClaim g"
    "followedByBenefit good"
    "\<not> paidToTest good"
  shows "anotherHasClaim good \<and> followedByBenefit good \<and> \<not> paidToTest good"
proof -
  have title: "anotherHasClaim good" by (rule the_authority_ascribed_to_augustine_treats_a_tithe_already_due_as_anothers_claim[where dueTithe=dueTithe]) (use assms in auto)+
  from title assms(3,4) show ?thesis by blast
qed

lemma affective_experience_of_goodness_need_not_express_speculative_doubt_about_divine_goodness:
  fixes experiencesGoodness doubtsGoodness :: "'p \<Rightarrow> bool"
    and worshipper :: "'p"
  assumes "experiencesGoodness worshipper"
    "\<not> doubtsGoodness worshipper"
  shows "\<not> (\<forall> p. experiencesGoodness p \<longrightarrow> doubtsGoodness p)"
  using assms by blast

lemma a_commanded_sign_for_the_peoples_instruction_need_not_test_the_petitioners_own_faith:
  fixes asksForManifestation seeksToResolveOwnDoubt personalTrial :: "'a \<Rightarrow> bool"
    and requestForSign :: "'a"
  assumes "asksForManifestation requestForSign"
    "\<not> seeksToResolveOwnDoubt requestForSign"
    "\<forall> a. personalTrial a \<longrightarrow> seeksToResolveOwnDoubt a"
  shows "\<exists> a. asksForManifestation a \<and> \<not> personalTrial a"
  using assms by (rule a_sign_asked_for_others_need_not_express_personal_doubt)

end
