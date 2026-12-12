theory The_Scope_Times_And_Recipients_Of_Judgment
  imports The_Rule_The_Visible_Judge_And_The_Titles_Of_Office
begin

lemma the_refusal_to_arbitrate_an_inheritance_would_limit_jurisdiction_if_every_jurisdiction_were_always_exercised:
  fixes inheritance :: "'e"
    and authority administers :: "'e \<Rightarrow> bool"
  assumes "\<not> administers inheritance"
    "\<forall> e. authority e \<longrightarrow> administers e"
  shows "\<not> authority inheritance"
  using assms by blast

lemma authority_over_the_end_can_include_a_temporal_dispute_without_requiring_arbitration_during_christs_earthly_ministry:
  fixes christ :: "'p"
    and inheritance :: "'e"
    and overEnd :: "'p \<Rightarrow> bool"
    and concernsEnd :: "'e \<Rightarrow> bool"
    and jurisdiction arbitrates :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "overEnd christ"
    "concernsEnd inheritance"
    "\<forall> p e. overEnd p \<longrightarrow> concernsEnd e \<longrightarrow> jurisdiction p e"
    "\<not> arbitrates christ inheritance"
  shows "jurisdiction christ inheritance \<and> \<not> arbitrates christ inheritance"
proof -
  have right: "jurisdiction christ inheritance" by (rule authority_over_a_human_end_includes_deeds_ordered_to_that_end[where christ=christ and deed=inheritance and hasAuthorityOverEnd=overEnd and relatesToHumanEnd=concernsEnd and judges=jurisdiction, OF assms(1-3)])
  from right assms(4) show ?thesis by blast
qed

lemma the_incomplete_visible_subjection_in_hebrews_would_limit_authority_if_possession_always_required_visible_execution:
  fixes pending :: "'e"
    and visiblySubject underAuthority :: "'e \<Rightarrow> bool"
  assumes "\<not> visiblySubject pending"
    "\<forall> e. underAuthority e \<longrightarrow> visiblySubject e"
  shows "\<not> (\<forall> e. underAuthority e)"
  using assms by blast

lemma a_universal_grant_of_power_can_precede_the_complete_execution_of_what_it_orders:
  fixes pending :: "'e"
    and underPower alreadyExecuted :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. underPower e"
    "\<not> alreadyExecuted pending"
  shows "(\<exists> e. underPower e \<and> \<not> alreadyExecuted e) \<and> \<not> (\<forall> e. underPower e \<longrightarrow> alreadyExecuted e)"
  using assms by blast

lemma the_existence_of_judgments_before_the_incarnation_would_exclude_christs_agency_only_if_every_exercise_required_the_assumed_humanity:
  fixes earlier :: "'t"
    and divineJudgment humanityPresent byChrist :: "'t \<Rightarrow> bool"
  assumes "divineJudgment earlier"
    "\<not> humanityPresent earlier"
    "\<forall> t. byChrist t \<longrightarrow> humanityPresent t"
  shows "divineJudgment earlier \<and> \<not> byChrist earlier"
  using assms by blast

lemma judgment_by_the_word_before_the_incarnation_and_later_participation_by_the_assumed_soul_have_different_temporal_conditions:
  fixes before after :: "'t"
    and byWord byHumanParticipation :: "'t \<Rightarrow> bool"
  assumes "byWord before"
    "\<not> byHumanParticipation before"
    "byHumanParticipation after"
  shows "(\<exists> t. byWord t \<and> \<not> byHumanParticipation t) \<and> before \<noteq> after"
  using assms by metis

lemma the_unrestricted_grant_in_john_five_includes_each_human_matter_that_falls_under_judgment:
  fixes caseGiven :: "'e"
    and judicial entrusted :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. judicial e \<longrightarrow> entrusted e"
    "judicial caseGiven"
  shows "entrusted caseGiven"
  using assms by blast

lemma the_rich_man_and_the_thief_supply_instances_of_reward_and_punishment_before_the_general_resurrection:
  fixes richMan thief :: "'p"
    and departed pain aware joy beforeRising :: "'p \<Rightarrow> bool"
  assumes "departed richMan"
    "pain richMan"
    "\<forall> p. pain p \<longrightarrow> aware p"
    "joy thief"
    "\<forall> p. joy p \<longrightarrow> aware p"
    "beforeRising richMan \<and> beforeRising thief"
  shows "(beforeRising richMan \<and> pain richMan \<and> aware richMan) \<and> beforeRising thief \<and> joy thief \<and> aware thief"
  by (rule conjunct2[OF the_promise_to_the_thief_and_the_rich_mans_report_supply_two_cases_of_awareness_before_resurrection[where richMan=richMan and thief=thief and departed=departed and feelsPain=pain and aware=aware and rejoices=joy and beforeResurrection=beforeRising, OF assms(1-6)]])

lemma the_souls_settled_condition_can_coexist_with_an_incomplete_public_assessment_of_the_effects_of_a_life:
  fixes life :: "'e"
    and soulSettled effectsPending complete finalEffects :: "'e \<Rightarrow> bool"
  assumes "soulSettled life"
    "effectsPending life"
    "\<forall> e. effectsPending e \<longrightarrow> \<not> complete e"
    "\<forall> e. finalEffects e \<longrightarrow> complete e"
  shows "soulSettled life \<and> \<not> finalEffects life"
proof -
  have pending: "\<not> finalEffects life" by (rule events_not_yet_complete_can_prevent_a_final_public_assessment_of_their_effects[where deed=life and effectsPending=effectsPending and completeAssessment=complete and finalJudgmentOfEffects=finalEffects, OF assms(2-4)])
  from assms(1) pending show ?thesis by blast
qed

lemma a_ban_on_repeating_the_same_judgment_would_preclude_a_second_verdict_on_the_same_object_under_the_same_respect:
  fixes deed :: "'r"
    and alreadyJudged againSameRespect :: "'r \<Rightarrow> bool"
  assumes "alreadyJudged deed"
    "\<forall> r. alreadyJudged r \<longrightarrow> \<not> againSameRespect r"
  shows "\<not> againSameRespect deed"
  using assms by blast

lemma two_judgments_that_apply_to_one_person_can_differ_in_the_respect_considered:
  fixes person :: "'p"
    and personal historical :: "'r"
    and adjudged :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "adjudged person personal"
    "adjudged person historical"
    "personal \<noteq> historical"
  shows "\<exists> r s. r \<noteq> s \<and> adjudged person r \<and> adjudged person s"
  using assms by blast

lemma the_bodys_instrumental_part_in_merit_would_make_a_later_assessment_redundant_if_its_condition_were_already_fully_settled:
  fixes one :: "'p"
    and soulSettled bodySettled :: "'p \<Rightarrow> bool"
  assumes "soulSettled one"
    "\<forall> p. soulSettled p \<longrightarrow> bodySettled p"
  shows "bodySettled one"
  using assms by blast

lemma the_bodys_continuing_mutability_breaks_the_transfer_from_the_state_of_the_separated_soul:
  fixes one :: "'p"
    and soulFixed bodyChanging bodyFinal :: "'p \<Rightarrow> bool"
  assumes "soulFixed one"
    "bodyChanging one"
    "\<forall> p. bodyChanging p \<longrightarrow> \<not> bodyFinal p"
  shows "soulFixed one \<and> \<not> (\<forall> p. soulFixed p \<longrightarrow> bodyFinal p)"
  using assms by blast

lemma johns_last_day_and_the_present_judgment_can_be_distinguished_by_their_time:
  fixes now last :: "'t"
    and judgesAt :: "'t \<Rightarrow> bool"
  assumes "judgesAt now"
    "judgesAt last"
    "now \<noteq> last"
  shows "\<exists> t u. t \<noteq> u \<and> judgesAt t \<and> judgesAt u"
  using assms by blast

lemma the_prior_settlement_of_the_angels_essential_outcome_would_exclude_a_later_judgment_if_every_later_judgment_reopened_that_outcome:
  fixes angel :: "'p"
    and essentialFixed judgedLater :: "'p \<Rightarrow> bool"
  assumes "essentialFixed angel"
    "\<forall> p. essentialFixed p \<longrightarrow> \<not> judgedLater p"
  shows "\<not> judgedLater angel"
  using assms by blast

lemma the_original_retribution_of_angels_can_remain_settled_while_their_ministry_has_a_later_judicial_order:
  fixes christ :: "'p"
    and judgesMinistry assignsOriginal :: "'p \<Rightarrow> bool"
  assumes "judgesMinistry christ"
    "assignsOriginal christ"
  shows "\<exists> p. judgesMinistry p \<and> assignsOriginal p"
  by (rule judgment_of_angelic_ministry_and_original_angelic_retribution_have_different_respects[where christ=christ and judgesMinistryAsMan=judgesMinistry and assignsOriginalRewardAsWord=assignsOriginal, OF assms(1,2)])

lemma participation_in_judgment_would_exclude_being_judged_if_these_roles_were_absolutely_exclusive:
  fixes angel :: "'p"
    and judges judged :: "'p \<Rightarrow> bool"
  assumes "judges angel"
    "\<forall> p. judges p \<longrightarrow> \<not> judged p"
  shows "\<not> judged angel"
  using assms by blast

lemma the_spiritual_judge_can_judge_other_matters_and_still_be_measured_by_truth:
  fixes angel :: "'p"
    and judgesLower measuredByTruth :: "'p \<Rightarrow> bool"
  assumes "judgesLower angel"
    "measuredByTruth angel"
  shows "\<not> (\<forall> p. judgesLower p \<longrightarrow> \<not> measuredByTruth p)"
  using assms by blast

lemma universal_providence_would_require_another_governor_only_if_judgment_through_christs_humanity_introduced_another_person:
  fixes christ lord :: "'p"
    and governs :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. governs p \<longrightarrow> p = lord"
    "christ \<noteq> lord"
  shows "\<not> governs christ"
  using assms by blast

lemma government_through_christs_humanity_introduces_no_second_personal_governor_distinct_from_the_word:
  fixes incarnate lord :: "'p"
    and governs :: "'p \<Rightarrow> bool"
  assumes "incarnate = lord"
    "governs incarnate"
  shows "governs lord \<and> \<not> (incarnate \<noteq> lord \<and> governs incarnate)"
  using assms by metis

lemma pauls_promise_of_judgment_over_angels_entails_authority_in_the_one_from_whom_the_saints_receive_it:
  fixes saint christ :: "'p"
    and judgesAngels :: "'p \<Rightarrow> bool"
    and commissionedBy :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "judgesAngels saint"
    "commissionedBy saint christ"
    "\<forall> a b. commissionedBy a b \<longrightarrow> judgesAngels a \<longrightarrow> judgesAngels b"
  shows "judgesAngels christ"
  using assms by blast

end
