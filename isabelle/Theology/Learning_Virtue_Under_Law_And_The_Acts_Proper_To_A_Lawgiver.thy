theory Learning_Virtue_Under_Law_And_The_Acts_Proper_To_A_Lawgiver
  imports Moral_Effects_Of_Law Revealed_Direction_The_Two_Testaments_And_The_Law_Of_The_Members
begin

lemma the_divine_source_of_infused_virtue_excludes_legal_formation_only_if_every_way_law_makes_good_would_have_to_infuse_a_virtue:
  fixes law :: "'x"
    and makesGood infusesVirtue divine :: "'x \<Rightarrow> bool"
  assumes "\<not> divine law"
    "\<forall> x. infusesVirtue x \<longrightarrow> divine x"
    "\<forall> x. makesGood x \<longrightarrow> infusesVirtue x"
  shows "\<not> makesGood law"
  using assms by blast

lemma habituation_can_cause_an_acquired_virtue_and_dispose_a_subject_for_an_infused_virtue_without_causing_its_infusion:
  fixes learner :: "'s"
    and directedPractice accustomed acquired preparedForInfused :: "'s \<Rightarrow> bool"
    and infusesByPractice :: "'s \<Rightarrow> bool"
  assumes "directedPractice learner"
    "\<forall> s. directedPractice s \<longrightarrow> accustomed s"
    "\<forall> s. accustomed s \<longrightarrow> acquired s"
    "\<forall> s. accustomed s \<longrightarrow> preparedForInfused s"
    "\<not> infusesByPractice learner"
  shows "(acquired learner \<and> preparedForInfused learner \<and> \<not> infusesByPractice learner) \<and> \<not> (\<forall> s. preparedForInfused s \<longrightarrow> infusesByPractice s)"
  using assms by blast

lemma the_charge_of_circularity_requires_the_obedience_needed_to_benefit_from_law_to_presuppose_already_perfected_goodness:
  fixes beginner :: "'p"
    and benefits obeys perfect :: "'p \<Rightarrow> bool"
  assumes "\<not> perfect beginner"
    "\<forall> p. benefits p \<longrightarrow> obeys p"
    "\<forall> p. obeys p \<longrightarrow> perfect p"
  shows "\<not> benefits beginner"
  using assms by blast

lemma initial_obedience_from_fear_or_rational_judgment_can_precede_the_perfect_virtue_toward_which_the_law_directs:
  fixes novice :: "'p"
    and judgesShouldObey obeys perfected :: "'p \<Rightarrow> bool"
  assumes "judgesShouldObey novice"
    "\<not> perfected novice"
    "\<forall> p. judgesShouldObey p \<longrightarrow> obeys p"
  shows "(obeys novice \<and> \<not> perfected novice) \<and> \<not> (\<forall> p. obeys p \<longrightarrow> perfected p)"
  using assms by blast

lemma publicly_orderly_conduct_and_a_private_fault_challenge_identifying_civic_fitness_with_complete_goodness:
  fixes citizen :: "'p"
    and civicFitness privateFault completeGood :: "'p \<Rightarrow> bool"
  assumes "civicFitness citizen \<and> privateFault citizen"
    "\<forall> p. completeGood p \<longrightarrow> \<not> privateFault p"
  shows "(civicFitness citizen \<and> \<not> completeGood citizen) \<and> \<not> (\<forall> p. civicFitness p \<longrightarrow> completeGood p)"
  using assms by blast

lemma requiring_the_rulers_excellence_for_a_well_ordered_city_does_not_require_identical_office_or_excellence_of_every_obedient_citizen:
  fixes ruler citizen :: "'p"
    and governs obeys fitForOffice fullyGood :: "'p \<Rightarrow> bool"
  assumes "governs ruler"
    "\<forall> p. governs p \<longrightarrow> fitForOffice p \<longrightarrow> fullyGood p"
    "fitForOffice ruler"
    "obeys citizen"
    "\<not> fullyGood citizen"
  shows "(fullyGood ruler \<and> obeys citizen) \<and> ruler \<noteq> citizen \<and> \<not> (\<forall> p. obeys p \<longrightarrow> fullyGood p)"
  using assms by blast

lemma a_tyrants_private_end_challenges_goodness_as_the_aim_of_every_ordinance_called_a_law:
  fixes statute :: "'n"
    and namedLaw privateInterest aimsAtGood :: "'n \<Rightarrow> bool"
  assumes "namedLaw statute \<and> privateInterest statute"
    "\<forall> n. privateInterest n \<longrightarrow> \<not> aimsAtGood n"
  shows "\<not> (\<forall> n. namedLaw n \<longrightarrow> aimsAtGood n)"
  using assms by blast

lemma a_tyrannical_directive_can_aim_at_obedience_to_its_regime_and_still_fail_the_measure_of_unqualified_goodness:
  fixes subject :: "'p"
    and fits trueEnd good obeys :: "'p \<Rightarrow> bool"
  assumes "obeys subject"
    "\<forall> p. obeys p \<longrightarrow> fits p"
    "\<not> trueEnd subject"
    "\<forall> p. good p \<longrightarrow> trueEnd p"
  shows "(obeys subject \<and> fits subject \<and> \<not> good subject) \<and> \<not> (\<forall> p. obeys p \<longrightarrow> good p)"
proof -
  have fits: "fits subject" using assms(1,2) by blast
  note relative = relative_fitness_for_a_regime_falls_short_of_unqualified_goodness[where a=subject and fitsRegime=fits and trueEnd=trueEnd and absolutelyGood=good, OF fits assms(3,4)]
  from relative assms(1) show ?thesis by blast
qed

lemma aristotles_legislator_aims_at_the_formation_of_citizens_without_guaranteeing_that_every_enactment_succeeds:
  fixes legislator :: "'p"
    and legislates aimsAtVirtue :: "'p \<Rightarrow> bool"
  assumes "legislates legislator"
    "\<forall> p. legislates p \<longrightarrow> aimsAtVirtue p"
  shows "aimsAtVirtue legislator"
  using assms by blast

lemma describing_all_law_as_command_excludes_a_separate_prohibition_only_if_the_broad_description_is_exclusive:
  fixes norm :: "'n"
    and legal commonPrecept prohibits :: "'n \<Rightarrow> bool"
  assumes "legal norm"
    "\<forall> n. legal n \<longrightarrow> commonPrecept n"
    "\<forall> n. commonPrecept n \<longrightarrow> \<not> prohibits n"
  shows "\<not> prohibits norm"
  using assms by blast

lemma a_prohibition_counts_as_a_precept_in_the_broad_sense_by_commanding_abstention_from_an_evil:
  fixes norm :: "'n"
    and wrong :: "'a"
    and prohibits ordersOmission :: "'n \<Rightarrow> 'a \<Rightarrow> bool"
    and broadPrecept :: "'n \<Rightarrow> bool"
  assumes "prohibits norm wrong"
    "\<forall> n a. prohibits n a \<longrightarrow> ordersOmission n a"
    "\<forall> n a. ordersOmission n a \<longrightarrow> broadPrecept n"
  shows "(prohibits norm wrong \<and> broadPrecept norm) \<and> \<not> (\<forall> n. broadPrecept n \<longrightarrow> \<not> prohibits n wrong)"
  using assms by blast

lemma an_act_urging_a_better_good_would_be_more_proper_to_law_only_if_the_rank_of_the_good_determined_legal_office:
  fixes counsel command :: "'a"
    and aimsHigher moreProper :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "aimsHigher counsel command"
    "\<forall> a b. aimsHigher a b \<longrightarrow> moreProper a b"
  shows "moreProper counsel command"
  using assms by blast

lemma a_private_counsel_in_first_corinthians_seven_shows_that_giving_counsel_does_not_require_the_office_of_lawgiver:
  fixes adviser :: "'p"
    and counsels legislatesForCommunity :: "'p \<Rightarrow> bool"
  assumes "counsels adviser"
    "\<not> legislatesForCommunity adviser"
  shows "(\<exists> p. counsels p \<and> \<not> legislatesForCommunity p) \<and> \<not> (\<forall> p. counsels p \<longrightarrow> legislatesForCommunity p)"
  using assms by blast

lemma the_reward_analogy_requires_equal_legal_status_for_every_mode_of_inducing_a_person_to_act_well:
  fixes reward sanction :: "'a"
    and induces properAct :: "'a \<Rightarrow> bool"
  assumes "induces reward \<and> induces sanction"
    "properAct sanction"
    "\<forall> a b. induces a \<longrightarrow> induces b \<longrightarrow> properAct b \<longrightarrow> properAct a"
  shows "properAct reward"
  using assms by blast

lemma the_capacity_to_reward_outside_public_office_distinguishes_it_from_the_authority_required_for_a_legal_penalty:
  fixes privatePerson :: "'p"
    and rewards minister imposesLegalPenalty :: "'p \<Rightarrow> bool"
  assumes "rewards privatePerson"
    "\<not> minister privatePerson"
    "\<forall> p. imposesLegalPenalty p \<longrightarrow> minister p"
  shows "(rewards privatePerson \<and> \<not> imposesLegalPenalty privatePerson) \<and> \<not> (\<forall> p. rewards p \<longrightarrow> minister p)"
  using assms by blast

lemma a_deed_done_only_through_servile_fear_lacks_the_good_manner_of_acting_even_where_the_deed_is_good:
  fixes deed :: "'a"
    and externallyGood onlyFear doneWell :: "'a \<Rightarrow> bool"
  assumes "externallyGood deed \<and> onlyFear deed"
    "\<forall> a. onlyFear a \<longrightarrow> \<not> doneWell a"
  shows "(externallyGood deed \<and> \<not> doneWell deed) \<and> \<not> (\<forall> a. externallyGood a \<longrightarrow> doneWell a)"
  using assms by blast

lemma a_good_action_first_taken_from_fear_can_become_willing_and_pleasant_with_habituation:
  fixes start later :: "'s"
    and actsWellOutwardly onlyFear habituallyPractices choosesGladly :: "'s \<Rightarrow> bool"
  assumes "actsWellOutwardly start \<and> onlyFear start"
    "habituallyPractices later"
    "habituallyPractices later \<longrightarrow> choosesGladly later"
    "\<forall> s. choosesGladly s \<longrightarrow> \<not> onlyFear s"
  shows "(actsWellOutwardly start \<and> onlyFear start) \<and> (choosesGladly later \<and> \<not> onlyFear later) \<and> start \<noteq> later"
  using assms by blast

lemma isidores_examples_distinguish_permission_prohibition_and_sanction_within_the_broader_juridical_analysis:
  fixes reward restriction penalty :: "'e"
    and permitting prohibiting sanctioning :: "'f"
    and functionOf :: "'e \<Rightarrow> 'f"
  assumes "functionOf reward = permitting \<and> functionOf restriction = prohibiting \<and> functionOf penalty = sanctioning"
    "permitting \<noteq> prohibiting \<and> prohibiting \<noteq> sanctioning \<and> permitting \<noteq> sanctioning"
  shows "reward \<noteq> restriction \<and> restriction \<noteq> penalty \<and> reward \<noteq> penalty"
  using assms by metis

end
