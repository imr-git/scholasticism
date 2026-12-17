theory The_Missing_Premise_And_The_Duty_To_Inquire
  imports Omission_Voluntary_Control_And_The_Two_Rules_Of_Action Lombard_Knowledge_And_Authorship_Arguments Ignorance_Mercy_And_The_Scope_Of_The_Roman_Gloss
begin

lemma releasing_the_obstacle_can_explain_the_motion_of_a_body_without_giving_it_its_prior_tendency:
  fixes laden released :: "'t"
    and tends blocked moves :: "'t \<Rightarrow> bool"
  assumes "tends laden \<and> tends released"
    "blocked laden \<and> \<not> blocked released"
    "\<forall> t. blocked t \<longrightarrow> \<not> moves t"
    "\<forall> t. tends t \<longrightarrow> \<not> blocked t \<longrightarrow> moves t"
  shows "(tends laden \<and> \<not> moves laden) \<and> (tends released \<and> moves released) \<and> laden \<noteq> released \<and> \<not> (\<forall> t. tends t \<longrightarrow> moves t)"
  using assms by blast

lemma the_psalmists_petition_in_both_psalters_mentions_youthful_faults_while_the_greek_version_explicitly_extends_it_to_acts_of_ignorance:
  fixes greek hebrew :: "'w"
    and youth ignorance :: "'a"
    and asksRemission explicitlyNames :: "'w \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "explicitlyNames greek youth \<and> explicitlyNames hebrew youth"
    "explicitlyNames greek ignorance \<and> \<not> explicitlyNames hebrew ignorance"
    "\<forall> w a. explicitlyNames w a \<longrightarrow> asksRemission w a"
  shows "(asksRemission greek youth \<and> asksRemission hebrew youth \<and> asksRemission greek ignorance) \<and> \<not> explicitlyNames hebrew ignorance \<and> greek \<noteq> hebrew \<and> \<not> (\<forall> a. explicitlyNames greek a \<longrightarrow> explicitlyNames hebrew a)"
  using assms by blast

lemma the_pauline_warning_can_disapprove_a_disruptive_claimant_while_a_believer_unable_to_comprehend_the_trinity_remains_within_the_promise:
  fixes claimant beginner :: "'p"
    and toldUnknown judged known approved lacksInsight trusts reachesLife :: "'p \<Rightarrow> bool"
  assumes "toldUnknown claimant"
    "\<forall> p. toldUnknown p \<longrightarrow> judged p"
    "\<forall> p. judged p \<longrightarrow> known p"
    "\<forall> p. toldUnknown p \<longrightarrow> \<not> approved p"
    "lacksInsight beginner \<and> trusts beginner"
    "\<forall> p. trusts p \<longrightarrow> reachesLife p"
    "\<forall> p. reachesLife p \<longrightarrow> approved p"
  shows "(known claimant \<and> \<not> approved claimant) \<and> (lacksInsight beginner \<and> reachesLife beginner \<and> \<not> toldUnknown beginner) \<and> claimant \<noteq> beginner \<and> \<not> (\<forall> p. lacksInsight p \<longrightarrow> toldUnknown p)"
proof -
 note h = the_verdict_of_nonrecognition_identifies_a_disapproved_person_already_known_to_the_judge[where hearer=claimant and toldUnknown=toldUnknown and judged=judged and known=known and approved=approved, OF assms(1-4)]
 from h assms(1,4-7) show ?thesis by blast
qed

lemma the_celestial_questioners_can_receive_an_answer_they_previously_lacked_while_exercising_their_desire_to_learn:
  fixes before after :: "'t"
    and lacks asks informed understands refuses :: "'t \<Rightarrow> bool"
  assumes "lacks before \<and> asks before"
    "informed after"
    "\<forall> t. informed t \<longrightarrow> understands t"
    "\<forall> t. lacks t \<longrightarrow> \<not> understands t"
    "\<forall> t. asks t \<longrightarrow> \<not> refuses t"
  shows "(lacks before \<and> \<not> understands before \<and> \<not> refuses before) \<and> understands after \<and> before \<noteq> after \<and> \<not> (\<forall> t. lacks t \<longrightarrow> refuses t)"
  using assms by blast

lemma the_duty_to_learn_can_apply_when_an_office_requires_it_without_making_every_intervening_moment_of_ignorance_a_new_fault:
  fixes appointed intervening :: "'t"
    and standing due absent omits culpable :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. standing t"
    "due appointed \<and> \<not> due intervening"
    "absent appointed \<and> absent intervening"
    "omits appointed \<and> omits intervening"
    "\<forall> t. omits t \<longrightarrow> (culpable t \<longleftrightarrow> due t)"
  shows "(absent appointed \<and> standing appointed \<and> culpable appointed) \<and> (absent intervening \<and> standing intervening \<and> \<not> culpable intervening) \<and> appointed \<noteq> intervening \<and> \<not> (\<forall> t. absent t \<longrightarrow> culpable t)"
proof -
 note h = an_affirmative_precept_can_bind_throughout_while_requiring_performance_only_at_a_particular_time[where dueTime=appointed and otherTime=intervening and preceptBinds=standing and dueNow=due and omitted=omits and culpable=culpable, OF assms(1,2,4,5)]
 from h assms(2,3) show ?thesis by blast
qed

lemma unwanted_ignorance_and_a_refusal_to_seek_or_to_accept_healing_have_different_objects_of_blame_in_augustines_reply:
  fixes ignorance neglect wound refusal :: "'a"
    and inherited omittedInquiry rejectsHealing fault :: "'a \<Rightarrow> bool"
  assumes "inherited ignorance \<and> inherited wound"
    "omittedInquiry neglect \<and> rejectsHealing refusal"
    "\<forall> a. inherited a \<longrightarrow> \<not> fault a"
    "\<forall> a. omittedInquiry a \<longrightarrow> fault a"
    "\<forall> a. rejectsHealing a \<longrightarrow> fault a"
  shows "(\<not> fault ignorance \<and> fault neglect \<and> ignorance \<noteq> neglect) \<and> (\<not> fault wound \<and> fault refusal \<and> wound \<noteq> refusal)"
  using assms by blast

lemma later_regret_and_the_choice_one_would_have_made_with_knowledge_are_separate_tests_in_the_two_accounts_of_unwilling_action:
  fixes one two :: "'p"
    and throughIgnorance regrets calledInvoluntary wouldRefrain :: "'p \<Rightarrow> bool"
  assumes "throughIgnorance one \<and> throughIgnorance two"
    "regrets one \<and> \<not> regrets two"
    "\<forall> p. throughIgnorance p \<longrightarrow> (calledInvoluntary p \<longleftrightarrow> regrets p)"
  shows "(calledInvoluntary one \<and> \<not> calledInvoluntary two \<and> one \<noteq> two) \<and> ((\<forall> p. regrets p \<longrightarrow> wouldRefrain p) \<longrightarrow> wouldRefrain one) \<and> ((\<forall> p. wouldRefrain p \<longrightarrow> regrets p) \<longrightarrow> \<not> wouldRefrain two)"
  using assms by blast

lemma pauls_case_can_satisfy_the_counterfactual_test_for_ignorance_while_mercy_still_answers_to_a_real_offense:
  fixes paul :: "'p"
    and ignorant wouldRefrain partlyExcused committed needsMercy innocent :: "'p \<Rightarrow> bool"
  assumes "ignorant paul \<and> wouldRefrain paul"
    "committed paul"
    "\<forall> p. ignorant p \<longrightarrow> wouldRefrain p \<longrightarrow> partlyExcused p"
    "\<forall> p. committed p \<longrightarrow> needsMercy p"
    "\<forall> p. innocent p \<longrightarrow> \<not> committed p"
  shows "(partlyExcused paul \<and> needsMercy paul \<and> \<not> innocent paul) \<and> \<not> (\<forall> p. partlyExcused p \<longrightarrow> innocent p)"
  using assms by blast

lemma the_law_on_drunken_offenders_can_double_the_sanction_for_the_same_kind_of_deed_without_fixing_its_individual_degree_of_voluntariness:
  fixes sober intoxicated :: "'a"
    and sameKind :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and penalty awareness :: "'a \<Rightarrow> nat"
  assumes "penalty intoxicated = penalty sober + penalty sober"
    "0 < penalty sober"
    "sameKind sober intoxicated"
    "awareness intoxicated < awareness sober"
  shows "sameKind sober intoxicated \<and> penalty sober < penalty intoxicated \<and> awareness intoxicated < awareness sober \<and> \<not> (\<forall> x y. penalty x < penalty y \<longrightarrow> awareness x < awareness y)"
proof -
 from assms have h: "penalty sober < penalty intoxicated" by simp
 from h assms(3,4) show ?thesis using less_asym by blast
qed

lemma a_course_of_study_can_explain_possession_of_a_learned_truth_while_preparation_for_grace_still_leaves_the_gift_to_the_giver:
  fixes science grace :: "'g"
    and prepared humanlyAcquired bestowed :: "'g \<Rightarrow> bool"
  assumes "prepared science \<and> humanlyAcquired science"
    "prepared grace \<and> bestowed grace"
    "\<forall> g. bestowed g \<longrightarrow> \<not> humanlyAcquired g"
  shows "(prepared science \<and> humanlyAcquired science) \<and> (prepared grace \<and> \<not> humanlyAcquired grace) \<and> science \<noteq> grace \<and> \<not> (\<forall> g. prepared g \<longrightarrow> humanlyAcquired g)"
  using assms by blast

lemma accepting_the_loss_of_knowledge_as_the_price_of_unrestrained_action_differs_from_foreseeing_that_loss_as_a_side_effect:
  fixes affected negligent :: "'p"
    and foresees choosesLoss pursuesFreedom studies indirectlyVoluntary directlyVoluntary :: "'p \<Rightarrow> bool"
  assumes "foresees affected \<and> choosesLoss affected \<and> pursuesFreedom affected"
    "foresees negligent \<and> \<not> choosesLoss negligent \<and> \<not> studies negligent"
    "\<forall> p. choosesLoss p \<longrightarrow> pursuesFreedom p \<longrightarrow> directlyVoluntary p"
    "\<forall> p. directlyVoluntary p \<longrightarrow> choosesLoss p"
    "\<forall> p. foresees p \<longrightarrow> \<not> studies p \<longrightarrow> indirectlyVoluntary p"
  shows "(directlyVoluntary affected \<and> foresees affected) \<and> (indirectlyVoluntary negligent \<and> \<not> directlyVoluntary negligent) \<and> affected \<noteq> negligent \<and> \<not> (\<forall> p. foresees p \<longrightarrow> directlyVoluntary p)"
  using assms by blast

lemma permission_to_remain_uninstructed_does_not_itself_decide_whether_the_agent_will_meet_the_punitive_verdict_in_the_latin_reading:
  fixes first second :: "'r"
    and permits pronouncesLater :: "'r \<Rightarrow> bool"
  assumes "permits first \<and> permits second"
    "pronouncesLater first \<and> \<not> pronouncesLater second"
  shows "(permits first \<and> pronouncesLater first) \<and> (permits second \<and> \<not> pronouncesLater second) \<and> first \<noteq> second \<and> \<not> (\<forall> r. permits r \<longrightarrow> pronouncesLater r) \<and> \<not> (\<forall> r. permits r \<longrightarrow> \<not> pronouncesLater r)"
  using assms by blast

end
