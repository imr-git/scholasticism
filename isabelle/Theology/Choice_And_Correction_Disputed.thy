theory Choice_And_Correction_Disputed
  imports Jurisdiction_And_Care_Disputed Faith_Heresy
begin

lemma classifying_an_act_only_by_the_faculty_of_choice_would_displace_its_intellectual_object:
  fixes chosenByAppetite solelyAppetitive intellectualRefusal :: "'a \<Rightarrow> bool"
    and selection :: "'a"
  assumes "chosenByAppetite selection"
    "\<forall> a. chosenByAppetite a \<longrightarrow> solelyAppetitive a"
    "\<forall> a. solelyAppetitive a \<longrightarrow> \<not> intellectualRefusal a"
  shows "\<not> intellectualRefusal selection"
  using assms by blast

lemma a_temporal_reward_can_be_a_remote_motive_for_formulating_a_doctrinal_position:
  fixes pursuesStatus motivatedByPride :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "pursuesStatus choice"
    "\<forall> a. pursuesStatus a \<longrightarrow> motivatedByPride a"
  shows "\<exists> a. pursuesStatus a \<and> motivatedByPride a"
  using assms by blast

lemma taking_two_descriptions_as_exclusive_would_set_a_work_of_the_flesh_outside_intellectual_faults:
  fixes workOfFlesh intellectualFault :: "'a \<Rightarrow> bool"
    and sectarianChoice :: "'a"
  assumes "workOfFlesh sectarianChoice"
    "\<forall> a. workOfFlesh a \<longrightarrow> \<not> intellectualFault a"
  shows "\<not> intellectualFault sectarianChoice"
  using assms by blast

lemma the_false_content_of_an_opinion_can_be_opposed_to_a_truth_professed:
  fixes affirms contraryToRule conflictsWithProfession :: "'c \<Rightarrow> bool"
    and teaching :: "'c"
  assumes "affirms teaching"
    "contraryToRule teaching"
    "\<forall> c. affirms c \<longrightarrow> contraryToRule c \<longrightarrow> conflictsWithProfession c"
  shows "conflictsWithProfession teaching"
  using assms by blast

lemma choosing_which_claim_to_admit_can_move_the_intellect_that_judges_it:
  fixes moves elicits :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and will intellect :: "'p"
    and judgmentAct :: "'a"
  assumes "moves will judgmentAct"
    "elicits intellect judgmentAct"
    "will \<noteq> intellect"
  shows "\<exists> a. moves will a \<and> elicits intellect a \<and> will \<noteq> intellect"
  using assms by blast

lemma an_immediate_object_and_a_remote_end_can_supply_different_descriptions_of_one_action:
  fixes immediate remote :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and doctrinalChoice :: "'a"
    and opinion glory :: "'e"
  assumes "immediate doctrinalChoice opinion"
    "remote doctrinalChoice glory"
    "opinion \<noteq> glory"
  shows "\<exists> a. \<exists> x y. x \<noteq> y \<and> immediate a x \<and> remote a y"
  using assms by blast

lemma a_sensible_or_imaginative_cause_can_move_an_act_with_an_intellectual_object:
  fixes sensibleMotive intellectualObject :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "sensibleMotive choice"
    "intellectualObject choice"
  shows "\<not> (\<forall> a. sensibleMotive a \<longrightarrow> \<not> intellectualObject a)"
  using assms by blast

lemma historically_diverse_uses_of_the_word_sect_need_not_designate_a_dispute_about_christian_articles:
  fixes calledSect disputesChristianArticle :: "'a \<Rightarrow> bool"
    and ancientCase :: "'a"
  assumes "calledSect ancientCase"
    "\<not> disputesChristianArticle ancientCase"
  shows "\<not> (\<forall> a. calledSect a \<longrightarrow> disputesChristianArticle a)"
  using assms by blast

lemma the_objectors_examples_of_words_and_interpretations_require_an_account_of_their_relation_to_content:
  fixes mentionsWords concernsInterpretation :: "'e \<Rightarrow> bool"
    and disputedReading :: "'e"
  assumes "mentionsWords disputedReading"
    "concernsInterpretation disputedReading"
  shows "\<exists> e. mentionsWords e \<and> concernsInterpretation e"
  using assms by blast

lemma a_disagreement_among_recognized_teachers_supplies_a_counterexample_to_treating_every_difference_as_heresy:
  fixes concernsFaith classifiedAsHeresy :: "'d \<Rightarrow> bool"
    and scholarlyDispute :: "'d"
  assumes "concernsFaith scholarlyDispute"
    "\<not> classifiedAsHeresy scholarlyDispute"
  shows "\<not> (\<forall> d. concernsFaith d \<longrightarrow> classifiedAsHeresy d)"
  using assms by blast

lemma augustines_diagnostic_requires_persistence_in_the_doctrine_at_issue_after_correction:
  fixes persistsIn :: "'p \<Rightarrow> 'd \<Rightarrow> bool"
    and harmfulTeaching concernsFaith :: "'d \<Rightarrow> bool"
    and person :: "'p"
    and doctrine :: "'d"
  assumes "persistsIn person doctrine"
    "harmfulTeaching doctrine"
    "\<forall> d. harmfulTeaching d \<longrightarrow> concernsFaith d"
  shows "\<exists> d. persistsIn person d \<and> concernsFaith d"
  using assms by blast

lemma the_relevant_profession_supplies_the_reference_for_a_dispute_within_a_community:
  fixes disputeIn concernsProfession :: "'d \<Rightarrow> 'c \<Rightarrow> bool"
    and episode :: "'d"
    and community :: "'c"
  assumes "disputeIn episode community"
    "\<forall> d c. disputeIn d c \<longrightarrow> concernsProfession d c"
  shows "\<exists> d. disputeIn d community \<and> concernsProfession d community"
  using assms by blast

lemma theological_consequences_of_a_wording_can_bear_on_the_truth_of_an_article:
  fixes article consequence :: "bool"
  assumes "article \<longrightarrow> consequence"
    "\<not> consequence"
  shows "\<not> article"
  using assms by (rule a_consequence_can_bear_indirectly_on_an_article)

lemma an_erroneous_view_held_open_to_correction_can_fail_the_condition_of_obstinacy:
  fixes mistaken readyToCorrect obstinate :: "'p \<Rightarrow> bool"
    and inquirer :: "'p"
  assumes "mistaken inquirer"
    "readyToCorrect inquirer"
    "\<forall> p. readyToCorrect p \<longrightarrow> \<not> obstinate p"
  shows "\<exists> p. mistaken p \<and> \<not> obstinate p"
  using assms by blast

lemma gentle_correction_requires_allowing_time_for_an_answer:
  fixes underAdmonition hasInterval completedAtOnce :: "'a \<Rightarrow> bool"
    and firstNotice :: "'a"
  assumes "underAdmonition firstNotice"
    "\<forall> a. underAdmonition a \<longrightarrow> hasInterval a"
    "\<forall> a. hasInterval a \<longrightarrow> \<not> completedAtOnce a"
  shows "\<not> completedAtOnce firstNotice"
  using assms by (rule seeking_correction_presupposes_time_for_an_answer)

lemma the_manifestation_of_constancy_is_a_possible_good_arising_from_a_doctrinal_trial:
  fixes occasionsTest displaysConstancy :: "'e \<Rightarrow> bool"
    and disagreement :: "'e"
  assumes "occasionsTest disagreement"
    "\<forall> e. occasionsTest e \<longrightarrow> displaysConstancy e"
  shows "\<exists> e. occasionsTest e \<and> displaysConstancy e"
  using assms by blast

lemma reading_the_tares_as_dissenters_yields_the_objections_appeal_for_restraint:
  fixes representedByTares leftUntilHarvest :: "'s \<Rightarrow> bool"
    and subjectOfReading :: "'s"
  assumes "representedByTares subjectOfReading"
    "\<forall> s. representedByTares s \<longrightarrow> leftUntilHarvest s"
  shows "leftUntilHarvest subjectOfReading"
  using assms by blast

lemma the_admonition_in_titus_names_more_than_one_occasion_of_correction:
  fixes correction :: "'t \<Rightarrow> bool"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and first second :: "'t"
  assumes "correction first \<and> correction second"
    "before first second"
    "\<forall> a. \<not> before a a"
  shows "\<exists> a b. correction a \<and> correction b \<and> a \<noteq> b"
  using assms by metis

lemma the_initial_corrections_provide_a_real_interval_in_the_reading_of_titus:
  fixes underAdmonition opportunityToRespond completedWithoutInterval :: "'a \<Rightarrow> bool"
    and firstNotice :: "'a"
  assumes "underAdmonition firstNotice"
    "\<forall> s. underAdmonition s \<longrightarrow> opportunityToRespond s"
    "\<forall> s. opportunityToRespond s \<longrightarrow> \<not> completedWithoutInterval s"
  shows "\<not> completedWithoutInterval firstNotice"
  using assms by (rule seeking_correction_presupposes_time_for_an_answer)

lemma a_benefit_arising_from_a_dispute_can_differ_from_what_the_disputant_intended:
  fixes occasionedStudy intendedStudy :: "'e \<Rightarrow> bool"
    and controversy :: "'e"
  assumes "occasionedStudy controversy"
    "\<not> intendedStudy controversy"
  shows "\<not> (\<forall> e. occasionedStudy e \<longrightarrow> intendedStudy e)"
  using assms by blast

lemma spiritual_exclusion_and_physical_eradication_are_distinct_objects_of_the_historical_dispute:
  fixes spiritualCensure physicalEradication :: "'a \<Rightarrow> bool"
    and exclusion :: "'a"
  assumes "spiritualCensure exclusion"
    "\<not> physicalEradication exclusion"
  shows "\<not> (\<forall> a. spiritualCensure a \<longrightarrow> physicalEradication a)"
  using assms by blast

lemma the_call_to_return_in_jeremiah_supports_receiving_the_person_who_returns:
  fixes returns receivedByGod oughtToBeReconciled :: "'p \<Rightarrow> bool"
    and penitent :: "'p"
  assumes "returns penitent"
    "\<forall> p. returns p \<longrightarrow> receivedByGod p"
    "\<forall> p. receivedByGod p \<longrightarrow> oughtToBeReconciled p"
  shows "oughtToBeReconciled penitent"
  using assms by blast

lemma the_injunction_of_repeated_forgiveness_covers_a_return_after_more_than_one_fault:
  fixes returns forgiven hasReturnedBefore :: "'p \<Rightarrow> bool"
    and penitent :: "'p"
  assumes "returns penitent"
    "hasReturnedBefore penitent"
    "\<forall> p. returns p \<longrightarrow> forgiven p"
  shows "\<exists> p. forgiven p \<and> hasReturnedBefore p"
  using assms by blast

lemma a_shared_wish_to_return_supports_equal_reception_only_under_a_rule_insensitive_to_prior_history:
  fixes seeksEntry oughtToReceive :: "'p \<Rightarrow> bool"
    and newcomer returning :: "'p"
  assumes "seeksEntry newcomer \<and> seeksEntry returning"
    "\<forall> p. seeksEntry p \<longrightarrow> oughtToReceive p"
  shows "oughtToReceive newcomer \<and> oughtToReceive returning"
  using assms by blast

lemma the_decretal_cited_in_the_counterauthority_presupposes_an_earlier_abjuration:
  fixes withinDecretalClass abjuredEarlier :: "'p \<Rightarrow> bool"
    and newcomer :: "'p"
  assumes "\<forall> p. withinDecretalClass p \<longrightarrow> abjuredEarlier p"
    "\<not> abjuredEarlier newcomer"
  shows "\<not> withinDecretalClass newcomer"
  using assms by blast

lemma a_judge_lacking_immediate_access_to_the_heart_cannot_infer_sincerity_from_every_profession:
  fixes professesReturn certainlyKnownSincere :: "'p \<Rightarrow> bool"
    and penitent :: "'p"
  assumes "professesReturn penitent"
    "\<not> certainlyKnownSincere penitent"
  shows "\<not> (\<forall> p. professesReturn p \<longrightarrow> certainlyKnownSincere p)"
  using assms by blast

lemma authority_to_forgive_a_personal_offense_differs_from_authority_over_anothers_claim:
  fixes ownOffense withinPersonalAuthority :: "'o \<Rightarrow> bool"
    and personal thirdParty :: "'o"
  assumes "ownOffense personal"
    "\<forall> x. ownOffense x \<longrightarrow> withinPersonalAuthority x"
    "\<not> withinPersonalAuthority thirdParty"
  shows "withinPersonalAuthority personal \<and> \<not> withinPersonalAuthority thirdParty"
  using assms by blast

lemma a_first_return_and_a_return_after_relapse_differ_in_the_relevant_history:
  fixes seeksReception previousReturnBroken :: "'p \<Rightarrow> bool"
    and newcomer relapsed :: "'p"
  assumes "seeksReception newcomer \<and> seeksReception relapsed"
    "\<not> previousReturnBroken newcomer"
    "previousReturnBroken relapsed"
  shows "(\<exists> p. seeksReception p \<and> \<not> previousReturnBroken p) \<and> (\<exists> p. seeksReception p \<and> previousReturnBroken p)"
  using assms by blast

end
