theory Shame_Conscience_And_The_Moral_Object_Of_Ridicule_Disputed
  imports Friendship_Reputation_And_The_Meaning_Of_A_Report_Disputed Justice_And_Derision
begin

lemma the_first_objection_identifies_derision_with_insult_by_way_of_a_third_term:
  fixes derision scoffing insult :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "derision speech"
    "\<forall> a. derision a \<longrightarrow> scoffing a"
    "\<forall> a. scoffing a \<longrightarrow> insult a"
  shows "insult speech"
  using assms by blast

lemma the_objection_from_public_and_private_speech_requires_those_two_modes_to_exhaust_the_relevant_moral_differences:
  fixes affront detraction separateKind :: "'a \<Rightarrow> bool"
    and remark :: "'a"
  assumes "affront remark \<or> detraction remark"
    "\<forall> a. affront a \<longrightarrow> \<not> separateKind a"
    "\<forall> a. detraction a \<longrightarrow> \<not> separateKind a"
  shows "\<not> separateKind remark"
  using assms by blast

lemma the_objection_about_injury_omits_the_distinct_good_of_an_untroubled_conscience:
  fixes disturbsConscience harmsListedExternalGoods :: "'a \<Rightarrow> bool"
    and remark :: "'a"
  assumes "disturbsConscience remark"
    "\<not> harmsListedExternalGoods remark"
  shows "\<not> (\<forall> a. disturbsConscience a \<longrightarrow> harmsListedExternalGoods a)"
  using assms by blast

lemma the_contrarys_distinction_of_jesting_and_serious_address_rules_out_identifying_the_named_cases:
  fixes presentedInPlay :: "'a \<Rightarrow> bool"
    and ridicule seriousAffront :: "'a"
  assumes "presentedInPlay ridicule"
    "\<not> presentedInPlay seriousAffront"
  shows "ridicule \<noteq> seriousAffront"
  using assms by metis

lemma differences_in_the_sign_used_do_not_require_a_difference_in_the_intended_shame:
  fixes intendedEffect :: "'a \<Rightarrow> 'e"
    and gesture word :: "'a"
    and shame :: "'e"
  assumes "gesture \<noteq> word"
    "intendedEffect gesture = shame"
    "intendedEffect word = shame"
  shows "gesture \<noteq> word \<and> intendedEffect gesture = intendedEffect word"
  using assms by metis

lemma the_persons_inward_shame_and_loss_of_standing_in_other_peoples_opinion_are_distinct_aims:
  fixes intendedEffect :: "'a \<Rightarrow> 'e"
    and derision detraction :: "'a"
    and shame reputationLoss :: "'e"
  assumes "intendedEffect derision = shame"
    "intendedEffect detraction = reputationLoss"
    "shame \<noteq> reputationLoss"
  shows "derision \<noteq> detraction"
  using assms by (rule an_intention_to_put_someone_to_shame_distinguishes_derision)

lemma disturbing_the_peace_of_conscience_is_a_specific_injury_if_inward_quiet_is_a_good:
  fixes deprivesOfInwardQuiet inflictsDistinctInjury :: "'a \<Rightarrow> bool"
    and humiliation :: "'a"
  assumes "deprivesOfInwardQuiet humiliation"
    "\<forall> a. deprivesOfInwardQuiet a \<longrightarrow> inflictsDistinctInjury a"
  shows "inflictsDistinctInjury humiliation"
  using assms by blast

lemma a_friendly_joke_challenges_a_universal_judgment_about_every_playful_utterance:
  fixes playful contraryToCharity :: "'a \<Rightarrow> bool"
    and friendlyJest :: "'a"
  assumes "playful friendlyJest"
    "\<not> contraryToCharity friendlyJest"
  shows "\<not> (\<forall> a. playful a \<longrightarrow> contraryToCharity a)"
  using assms by blast

lemma the_quotes_from_isidore_and_gregory_apply_mockery_by_interpretation_to_a_relapse_or_simulation:
  fixes interpretedAsMocking intendsMockery :: "'a \<Rightarrow> bool"
    and relapse :: "'a"
  assumes "interpretedAsMocking relapse"
    "\<not> intendsMockery relapse"
  shows "\<not> (\<forall> a. interpretedAsMocking a \<longrightarrow> intendsMockery a)"
  using assms by blast

lemma the_objection_from_jesting_requires_lightness_of_manner_to_bound_every_instances_gravity:
  fixes spokenInPlay graveContempt :: "'a \<Rightarrow> bool"
    and affront :: "'a"
  assumes "spokenInPlay affront"
    "graveContempt affront"
  shows "\<not> (\<forall> a. spokenInPlay a \<longrightarrow> \<not> graveContempt a)"
  using assms by blast

lemma the_reading_of_proverbs_three_and_the_psalm_requires_an_interpretation_of_divine_mockery_as_judgment:
  fixes underFigurativeMockery subjectToEternalJudgment mortal :: "'a \<Rightarrow> bool"
    and caseInText :: "'a"
  assumes "underFigurativeMockery caseInText"
    "\<forall> a. underFigurativeMockery a \<longrightarrow> subjectToEternalJudgment a"
    "\<forall> a. subjectToEternalJudgment a \<longrightarrow> mortal a"
  shows "mortal caseInText"
  using assms by blast

lemma charitable_play_with_one_person_can_coexist_with_contempt_for_a_different_person_being_mocked:
  fixes treatedCharitably :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and playmate target :: "'p"
    and joke :: "'a"
  assumes "treatedCharitably joke playmate"
    "\<not> treatedCharitably joke target"
  shows "playmate \<noteq> target \<and> \<not> (\<forall> p. treatedCharitably joke p)"
  using assms by metis

lemma implicit_similarity_to_mockery_in_a_venial_relapse_does_not_itself_supply_an_explicit_contemptuous_intention:
  fixes resemblesMockery explicitlyContempts :: "'a \<Rightarrow> bool"
    and recurrence :: "'a"
  assumes "resemblesMockery recurrence"
    "\<not> explicitlyContempts recurrence"
  shows "resemblesMockery recurrence \<and> \<not> (\<forall> a. resemblesMockery a \<longrightarrow> explicitlyContempts a)"
  using assms by blast

lemma the_playful_manner_does_not_itself_settle_whether_a_person_has_been_treated_as_of_little_worth:
  fixes defectSmall disregardsPerson :: "'a \<Rightarrow> bool"
    and caseInPoint :: "'a"
  assumes "defectSmall caseInPoint"
    "\<not> disregardsPerson caseInPoint"
  shows "\<not> (\<forall> a. defectSmall a \<longrightarrow> disregardsPerson a)"
  using assms by (rule making_light_of_a_person_differs_from_noticing_a_small_defect)

end
