theory Judicial_Determination_The_Language_Of_Commands_And_Temporal_Promises
  imports One_End_Moral_Instruction_And_Determinations_Of_Worship
begin

lemma augustines_pair_of_conduct_and_signification_excludes_a_distinct_judicial_kind_only_if_each_member_is_already_a_single_kind:
  fixes conduct signifies moral ceremonial :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. conduct p \<or> signifies p"
    "\<forall> p. conduct p \<longrightarrow> moral p"
    "\<forall> p. signifies p \<longrightarrow> ceremonial p"
  shows "\<forall> p. moral p \<or> ceremonial p"
  using assms by blast

lemma the_two_categories_of_direction_and_signification_can_leave_room_for_a_judicial_kind_within_direction:
  fixes rule principle :: "'p"
    and judicial moral directsLife :: "'p \<Rightarrow> bool"
  assumes "judicial rule \<and> moral principle"
    "\<not> moral rule"
    "\<forall> p. judicial p \<or> moral p \<longrightarrow> directsLife p"
  shows "(directsLife rule \<and> directsLife principle) \<and> \<not> (\<forall> p. directsLife p \<longrightarrow> moral p)"
  using assms by blast

lemma taking_every_rule_of_life_to_be_moral_in_the_technical_sense_would_include_judicial_rules_under_that_class:
  fixes judicialRule ruleOfLife technicallyMoral :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. judicialRule p \<longrightarrow> ruleOfLife p"
    "\<forall> p. ruleOfLife p \<longrightarrow> technicallyMoral p"
  shows "\<forall> p. judicialRule p \<longrightarrow> technicallyMoral p"
  using assms by blast

lemma judicial_determination_shares_its_rational_ground_with_moral_law_and_its_specificity_with_ceremony:
  fixes justice moral rite :: "'p"
    and fromReason determines :: "'p \<Rightarrow> bool"
  assumes "fromReason justice \<and> determines justice"
    "fromReason moral"
    "determines rite"
  shows "(fromReason justice \<and> fromReason moral) \<and> (determines justice \<and> determines rite)"
  using assms by blast

lemma a_judgment_executing_justice_would_be_wholly_moral_if_every_determination_of_a_virtuous_act_had_the_status_of_its_general_duty:
  fixes judicialRule executesJustice actOfVirtue moral :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. judicialRule p \<longrightarrow> executesJustice p"
    "\<forall> p. executesJustice p \<longrightarrow> actOfVirtue p"
    "\<forall> p. actOfVirtue p \<longrightarrow> moral p"
  shows "\<forall> p. judicialRule p \<longrightarrow> moral p"
  using assms by blast

lemma a_general_duty_of_justice_and_the_rule_that_determines_it_fall_under_distinct_grounds_of_classification:
  fixes general civil :: "'p"
    and natural moral judicial :: "'p \<Rightarrow> bool"
    and determines :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "natural general"
    "determines civil general"
    "\<forall> p. natural p \<longrightarrow> moral p"
    "\<forall> x p. natural p \<longrightarrow> determines x p \<longrightarrow> judicial x"
  shows "moral general \<and> judicial civil \<and> determines civil general"
  using assms by blast

lemma the_three_terms_in_deuteronomy_six_support_three_kinds_only_under_a_reading_of_precepts_as_moral_in_this_context:
  fixes first second third :: "'p"
    and termedPrecept termedCeremony termedJudgment moral ceremonial judicial :: "'p \<Rightarrow> bool"
  assumes "termedPrecept first \<and> termedCeremony second \<and> termedJudgment third"
    "\<forall> p. termedPrecept p \<longrightarrow> moral p"
    "\<forall> p. termedCeremony p \<longrightarrow> ceremonial p"
    "\<forall> p. termedJudgment p \<longrightarrow> judicial p"
  shows "(\<exists> p. moral p) \<and> (\<exists> p. ceremonial p) \<and> (\<exists> p. judicial p)"
  using assms by blast

lemma a_fourth_virtue_yields_a_fourth_kind_of_statute_only_if_legal_kinds_are_injective_in_the_kind_of_virtue_involved:
  fixes temperance justice :: "'v"
    and legalKind :: "'v \<Rightarrow> 'k"
  assumes "temperance \<noteq> justice"
    "\<forall> v w. legalKind v = legalKind w \<longrightarrow> v = w"
  shows "legalKind temperance \<noteq> legalKind justice"
  using assms by blast

lemma an_act_of_another_virtue_becomes_legally_regulable_under_the_aspect_of_what_is_due:
  fixes generousAct :: "'a"
    and ofLiberality prescribed due :: "'a \<Rightarrow> bool"
  assumes "ofLiberality generousAct \<and> prescribed generousAct"
    "\<forall> a. prescribed a \<longrightarrow> due a"
  shows "(ofLiberality generousAct \<and> due generousAct) \<and> \<not> (\<forall> a. ofLiberality a \<longrightarrow> \<not> due a)"
  using assms by blast

lemma a_fourth_word_for_a_command_in_deuteronomy_eleven_implies_a_fourth_kind_only_if_each_term_names_a_disjoint_kind:
  fixes mandate precept :: "'w"
    and denotes :: "'w \<Rightarrow> 'k"
  assumes "mandate \<noteq> precept"
    "\<forall> a b. denotes a = denotes b \<longrightarrow> a = b"
  shows "denotes mandate \<noteq> denotes precept"
  using assms by blast

lemma an_exhortation_to_keep_testimonies_would_add_a_kind_of_command_only_if_every_thing_to_be_kept_imposed_a_new_duty:
  fixes testimony :: "'s"
    and toBeKept enjoinsNewDuty :: "'s \<Rightarrow> bool"
  assumes "toBeKept testimony"
    "\<forall> s. toBeKept s \<longrightarrow> enjoinsNewDuty s"
  shows "enjoinsNewDuty testimony"
  using assms by blast

lemma calling_the_law_justifications_requires_a_further_kind_only_if_the_name_fixes_an_exclusive_class:
  fixes command :: "'p"
    and calledJustification inPriorDivision :: "'p \<Rightarrow> bool"
  assumes "calledJustification command"
    "\<forall> p. calledJustification p \<longrightarrow> \<not> inPriorDivision p"
  shows "\<not> inPriorDivision command"
  using assms by blast

lemma a_division_of_all_precepts_in_deuteronomy_does_not_classify_every_sentence_of_the_law_as_itself_a_precept:
  fixes testimony :: "'p"
    and supports imposes precept classified :: "'p \<Rightarrow> bool"
  assumes "supports testimony"
    "\<not> imposes testimony"
    "\<forall> p. precept p \<longrightarrow> imposes p"
    "\<forall> p. precept p \<longrightarrow> classified p"
  shows "(\<forall> p. precept p \<longrightarrow> classified p) \<and> (supports testimony \<and> \<not> precept testimony) \<and> \<not> (\<forall> p. supports p \<longrightarrow> precept p)"
proof -
  note testimonyCase = a_motive_for_observance_is_not_a_fourth_kind_of_precept[where testimony=testimony and supportsObservance=supports and imposesDuty=imposes and precept=precept, OF assms(1-3)]
  from testimonyCase assms(4) show ?thesis by blast
qed

lemma augustines_warning_against_cupidity_would_exclude_temporal_inducements_if_every_desire_for_a_temporal_good_were_cupidity:
  fixes learner :: "'p"
    and movedByTemporal covets growsInLove :: "'p \<Rightarrow> bool"
  assumes "movedByTemporal learner"
    "\<forall> p. movedByTemporal p \<longrightarrow> covets p"
    "\<forall> p. covets p \<longrightarrow> \<not> growsInLove p"
  shows "\<not> growsInLove learner"
  using assms by blast

lemma a_temporal_reward_desired_as_a_means_to_god_can_help_an_imperfect_learner_without_becoming_the_learners_end:
  fixes learner :: "'p"
    and desire moved towardsGod asMeans asEnd :: "'p \<Rightarrow> bool"
  assumes "desire learner"
    "asMeans learner"
    "\<forall> p. desire p \<longrightarrow> moved p"
    "\<forall> p. moved p \<longrightarrow> asMeans p \<longrightarrow> towardsGod p"
    "\<forall> p. asMeans p \<longrightarrow> \<not> asEnd p"
  shows "(towardsGod learner \<and> \<not> asEnd learner) \<and> \<not> (\<forall> p. desire p \<longrightarrow> asEnd p)"
proof -
  note goal = temporal_rewards_can_direct_learners_to_a_further_end[where learner=learner and desiresReward=desire and motivated=moved and directedToGod=towardsGod and rewardUsedAsMeans=asMeans, OF assms(1-4)]
  from goal assms(1,2,5) show ?thesis by blast
qed

lemma a_higher_laws_employment_of_temporal_motives_would_violate_the_analogy_of_higher_sciences_only_if_the_object_fixed_the_entire_rank_of_the_motive:
  fixes civil divine :: "'m"
    and temporal :: "'m \<Rightarrow> bool"
    and higher :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "temporal civil \<and> temporal divine"
    "\<forall> x y. temporal x \<longrightarrow> temporal y \<longrightarrow> \<not> higher x y"
  shows "\<not> higher divine civil"
  using assms by blast

lemma two_temporal_rewards_can_have_different_givers_which_makes_their_authoritative_ground_different:
  fixes earthly divine :: "'r"
    and human god :: "'g"
    and temporal :: "'r \<Rightarrow> bool"
    and source :: "'r \<Rightarrow> 'g"
  assumes "temporal earthly \<and> temporal divine"
    "source earthly = human \<and> source divine = god"
    "human \<noteq> god"
  shows "(temporal earthly \<and> temporal divine) \<and> source earthly \<noteq> source divine"
  using assms by metis

lemma the_shared_fortunes_in_ecclesiastes_defeat_a_rule_reading_every_persons_prosperity_as_proof_of_justice:
  fixes justPerson unjustPerson :: "'p"
    and just prospers :: "'p \<Rightarrow> bool"
  assumes "just justPerson \<and> \<not> just unjustPerson"
    "prospers justPerson \<and> prospers unjustPerson"
  shows "(\<exists> p. just p \<and> prospers p) \<and> \<not> (\<forall> p. prospers p \<longrightarrow> just p)"
  using assms by blast

lemma a_test_of_the_virtue_of_an_individual_can_coexist_with_a_claim_about_the_prosperity_of_the_community:
  fixes faithful :: "'p"
    and people :: "'c"
    and righteous distressed :: "'p \<Rightarrow> bool"
    and observes prospers :: "'c \<Rightarrow> bool"
  assumes "righteous faithful \<and> distressed faithful"
    "\<forall> c. observes c \<longrightarrow> prospers c"
    "observes people"
  shows "prospers people \<and> (righteous faithful \<and> distressed faithful) \<and> \<not> (\<forall> p. distressed p \<longrightarrow> \<not> righteous p)"
  using assms by blast

lemma isaiahs_conditional_promise_of_the_goods_of_the_land_can_motivate_only_if_its_audience_heeds_the_condition:
  fixes hearer :: "'p"
    and willing listens eatsProduce :: "'p \<Rightarrow> bool"
  assumes "willing hearer \<and> listens hearer"
    "\<forall> p. willing p \<longrightarrow> listens p \<longrightarrow> eatsProduce p"
  shows "(willing hearer \<and> listens hearer \<and> eatsProduce hearer) \<and> (\<not> eatsProduce hearer \<longrightarrow> \<not> (willing hearer \<and> listens hearer))"
  using assms by blast

end
