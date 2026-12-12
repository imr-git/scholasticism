theory The_Gift_That_Rewards_And_The_Turning_That_Prepares
  imports Lombard_Grace_Virtue_And_Exercise_Arguments The_Common_Good_And_Possibility_With_Assistance
begin

lemma matthews_invitation_to_enter_life_does_not_remove_the_need_to_specify_how_the_willing_agent_can_keep_the_commandments:
  fixes agent :: "'p"
    and willsLife addressedByPrecept canKeepAlone canMeritAlone :: "'p \<Rightarrow> bool"
  assumes "willsLife agent"
    "\<forall> p. willsLife p \<longrightarrow> addressedByPrecept p"
    "\<forall> p. addressedByPrecept p \<longrightarrow> canKeepAlone p"
    "\<forall> p. canKeepAlone p \<longrightarrow> canMeritAlone p"
  shows "canMeritAlone agent"
  using assms by blast

lemma a_will_prepared_by_grace_remains_the_will_that_performs_the_meritorious_deed:
  fixes agent :: "'p"
    and actsVoluntarily merits prepared :: "'p \<Rightarrow> bool"
  assumes "merits agent"
    "\<forall> p. merits p \<longrightarrow> actsVoluntarily p"
    "\<forall> p. merits p \<longrightarrow> prepared p"
  shows "(actsVoluntarily agent \<and> prepared agent) \<and> \<not> (\<forall> p. actsVoluntarily p \<longrightarrow> \<not> prepared p)"
  using assms by blast

lemma recompense_according_to_works_and_dominion_over_ones_actions_do_not_by_themselves_account_for_the_source_of_their_merit:
  fixes deed :: "'a"
    and governs assignedReward independent :: "'a \<Rightarrow> bool"
  assumes "governs deed \<and> assignedReward deed"
    "\<forall> a. governs a \<longrightarrow> assignedReward a \<longrightarrow> independent a"
  shows "independent deed"
  using assms by blast

lemma the_work_for_which_life_is_rendered_can_itself_be_a_gift_so_recompense_and_grace_are_compatible:
  fixes deed :: "'a"
    and rewarded doneInLove gifted :: "'a \<Rightarrow> bool"
  assumes "rewarded deed"
    "\<forall> a. rewarded a \<longrightarrow> doneInLove a"
    "\<forall> a. doneInLove a \<longrightarrow> gifted a"
  shows "(rewarded deed \<and> gifted deed) \<and> \<not> (\<forall> a. rewarded a \<longrightarrow> \<not> gifted a)"
  using assms by blast

lemma the_rule_for_an_attainable_natural_end_covers_eternal_life_only_if_that_end_is_itself_proportionate_to_nature:
  fixes life :: "'e"
    and humanEnd connatural reachableByNature :: "'e \<Rightarrow> bool"
  assumes "humanEnd life"
    "\<forall> e. humanEnd e \<longrightarrow> connatural e"
    "\<forall> e. connatural e \<longrightarrow> reachableByNature e"
  shows "reachableByNature life"
  using assms by blast

lemma capacity_to_reach_a_higher_end_with_help_exceeds_an_incapacity_to_reach_it_even_with_help:
  fixes treatable incurable :: "'p"
    and canWithAid canAlone :: "'p \<Rightarrow> bool"
  assumes "canWithAid treatable \<and> \<not> canWithAid incurable"
    "\<not> canAlone treatable"
  shows "(canWithAid treatable \<and> \<not> canAlone treatable) \<and> treatable \<noteq> incurable \<and> \<not> (\<forall> p. canWithAid p \<longrightarrow> canAlone p)"
  using assms by metis

lemma calling_eternal_life_gods_grace_points_to_the_mercy_that_conducts_the_recipient_to_it:
  fixes recipient :: "'p"
    and receivesLife ledByMercy independent :: "'p \<Rightarrow> bool"
  assumes "receivesLife recipient"
    "\<forall> p. receivesLife p \<longrightarrow> ledByMercy p"
    "\<forall> p. ledByMercy p \<longrightarrow> \<not> independent p"
  shows "ledByMercy recipient \<and> \<not> independent recipient"
  using assms by blast

lemma cultivating_a_field_can_be_genuinely_useful_while_its_natural_principle_is_insufficient_to_merit_the_supernatural_end:
  fixes field :: "'a"
    and useful merelyNatural proportionate merits aided :: "'a \<Rightarrow> bool"
  assumes "useful field"
    "merelyNatural field"
    "\<not> aided field"
    "\<forall> x. merits x \<longrightarrow> aided x"
    "\<forall> x. merelyNatural x \<longrightarrow> \<not> proportionate x"
    "\<forall> x. merits x \<longrightarrow> proportionate x"
  shows "(\<exists> x. useful x \<and> \<not> merits x) \<and> \<not> merits field \<and> \<not> (\<forall> x. useful x \<longrightarrow> merits x)"
proof -
  note exampleAct = acts_good_for_temporal_life_need_not_be_meritorious_acts_of_charity[where cultivation=field and useful=useful and meritorious=merits and aided=aided, OF assms(1,3,4)]
  note limitation = natural_acts_alone_do_not_merit_a_supernatural_end[where merelyNatural=merelyNatural and proportionateToGlory=proportionate and meritsGlory=merits and act=field, OF assms(2,5,6)]
  show ?thesis
  proof (intro conjI)
    from exampleAct show "\<exists> x. useful x \<and> \<not> merits x" .
    from limitation show "\<not> merits field" .
    from assms(1) limitation show "\<not> (\<forall> x. useful x \<longrightarrow> merits x)" by blast
  qed
qed

lemma the_call_to_return_in_zechariah_implies_an_unaided_turning_only_if_every_required_act_lies_within_unaided_power:
  fixes returnToGod :: "'a"
    and enjoined possible personallyUnaided :: "'a \<Rightarrow> bool"
  assumes "enjoined returnToGod"
    "\<forall> a. enjoined a \<longrightarrow> possible a"
    "\<forall> a. possible a \<longrightarrow> personallyUnaided a"
  shows "personallyUnaided returnToGod"
  using assms by blast

lemma jeremiah_and_lamentations_can_ascribe_the_same_conversion_to_the_willing_subject_and_to_the_god_whom_the_subject_asks_to_turn_him:
  fixes supplicant :: "'p"
    and turns freelyTurns moved :: "'p \<Rightarrow> bool"
  assumes "turns supplicant"
    "\<forall> p. turns p \<longrightarrow> freelyTurns p"
    "\<forall> p. turns p \<longrightarrow> moved p"
  shows "(freelyTurns supplicant \<and> moved supplicant) \<and> \<not> (\<forall> p. freelyTurns p \<longrightarrow> \<not> moved p)"
  using assms by blast

lemma the_promise_to_the_petitioner_does_not_determine_whether_the_act_of_asking_was_begun_without_help:
  fixes first second :: "'p"
    and asks givenGood beganWithHelp :: "'p \<Rightarrow> bool"
  assumes "asks first \<and> asks second"
    "\<forall> p. asks p \<longrightarrow> givenGood p"
    "beganWithHelp first \<and> \<not> beganWithHelp second"
  shows "(givenGood first \<and> givenGood second) \<and> \<not> (\<forall> p. givenGood p \<longrightarrow> \<not> beganWithHelp p) \<and> \<not> (\<forall> p. givenGood p \<longrightarrow> beganWithHelp p)"
  using assms by blast

lemma doing_what_lies_in_ones_power_may_be_attributable_to_the_person_as_moved_by_god:
  fixes person :: "'p"
    and doesWhatOneCan humanAct moved :: "'p \<Rightarrow> bool"
  assumes "doesWhatOneCan person"
    "\<forall> p. doesWhatOneCan p \<longrightarrow> humanAct p"
    "\<forall> p. humanAct p \<longrightarrow> moved p"
  shows "(humanAct person \<and> moved person) \<and> \<not> (\<forall> p. doesWhatOneCan p \<longrightarrow> \<not> moved p)"
  using assms by blast

lemma if_every_preceding_disposition_were_an_already_received_habit_the_first_habit_would_have_an_earlier_habit:
  fixes firstGift :: "'s"
    and habitual :: "'s \<Rightarrow> bool"
    and earlier :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "habitual firstGift \<and> \<not> (\<exists> h. habitual h \<and> earlier h firstGift)"
    "\<forall> h. habitual h \<longrightarrow> (\<exists> k. habitual k \<and> earlier k h)"
  shows "False"
  using assms by blast

lemma an_inward_motion_preparing_the_first_habit_need_not_itself_be_an_earlier_habit:
  fixes motion habit :: "'s"
    and habitual moves :: "'s \<Rightarrow> bool"
    and preparesFor :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "moves motion \<and> \<not> habitual motion"
    "habitual habit"
    "preparesFor motion habit"
  shows "(moves motion \<and> preparesFor motion habit \<and> habitual habit) \<and> motion \<noteq> habit \<and> \<not> (\<forall> s. preparesFor s habit \<longrightarrow> habitual s)"
  using assms by metis

lemma attributing_preparation_to_a_person_in_proverbs_would_establish_independence_only_on_an_exclusivity_rule_for_attribution:
  fixes preparation :: "'a"
    and human independent :: "'a \<Rightarrow> bool"
  assumes "human preparation"
    "\<forall> a. human a \<longrightarrow> independent a"
  shows "independent preparation"
  using assms by blast

lemma being_an_act_of_free_choice_and_being_drawn_to_the_end_can_be_true_of_one_preparation:
  fixes preparation :: "'a"
    and chosen drawn belongsToPerson :: "'a \<Rightarrow> bool"
  assumes "chosen preparation"
    "\<forall> a. chosen a \<longrightarrow> belongsToPerson a"
    "drawn preparation"
  shows "(belongsToPerson preparation \<and> drawn preparation) \<and> \<not> (\<forall> a. belongsToPerson a \<longrightarrow> \<not> drawn a)"
  using assms by blast

lemma if_preparing_to_come_to_christ_already_turns_the_person_toward_him_john_six_requires_the_fathers_drawing:
  fixes disciple :: "'p"
    and prepares comes drawn :: "'p \<Rightarrow> bool"
  assumes "prepares disciple"
    "\<forall> p. prepares p \<longrightarrow> comes p"
    "\<forall> p. comes p \<longrightarrow> drawn p"
  shows "drawn disciple"
  using assms by blast

lemma the_turning_toward_the_first_end_requires_an_inward_motion_even_when_no_anterior_habit_is_presupposed:
  fixes candidate :: "'p"
    and prepares turns moved possessesPriorHabit :: "'p \<Rightarrow> bool"
  assumes "prepares candidate"
    "\<forall> p. prepares p \<longrightarrow> turns p"
    "\<forall> p. turns p \<longrightarrow> moved p"
    "\<not> possessesPriorHabit candidate"
  shows "(moved candidate \<and> \<not> possessesPriorHabit candidate) \<and> \<not> (\<forall> p. prepares p \<longrightarrow> possessesPriorHabit p)"
proof -
  note motion = preparation_for_grace_itself_requires_divine_motion[where prepares=prepares and turnsToGod=turns and divinelyMoved=moved and a=candidate, OF assms(1-3)]
  from motion assms(1,4) show ?thesis by blast
qed

end
