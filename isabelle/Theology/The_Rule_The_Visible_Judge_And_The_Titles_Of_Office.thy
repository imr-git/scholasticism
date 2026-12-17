theory The_Rule_The_Visible_Judge_And_The_Titles_Of_Office
  imports Lombard_Mercy_Tribunal_And_Manifestation_Arguments The_Right_Hand_Shared_Glory_And_Received_Judgment
begin

lemma the_common_lordship_of_the_three_excludes_sole_divine_agency_in_judgment:
  fixes father son :: "'p"
    and lord judges :: "'p \<Rightarrow> bool"
  assumes "lord father"
    "\<forall> p. lord p \<longrightarrow> judges p"
    "father \<noteq> son"
  shows "\<not> (\<forall> p. judges p \<longrightarrow> p = son)"
  using assms by blast

lemma the_sons_special_judicial_title_is_consistent_with_judgment_exercised_by_the_trinity:
  fixes father son spirit :: "'p"
    and lastEvent :: "'e"
    and acts named :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and visible :: "'p \<Rightarrow> bool"
  assumes "father \<noteq> son"
    "acts father lastEvent \<and> acts son lastEvent"
    "acts spirit lastEvent"
    "named son lastEvent"
    "visible son"
    "\<forall> p. visible p \<longrightarrow> p = son"
  shows "(named son lastEvent \<and> \<not> (\<forall> p. acts p lastEvent \<longrightarrow> p = son)) \<and> acts spirit lastEvent"
proof -
  have distinction: "(named son lastEvent \<and> \<not> (\<forall> p. acts p lastEvent \<longrightarrow> p = son)) \<and> (visible son \<and> \<not> visible father) \<and> acts spirit lastEvent" by (rule the_common_divine_judgment_and_the_unique_visible_humanity_distinguish_who_acts_from_who_appears[where father=father and son=son and spirit=spirit and lastJudgment=lastEvent and acts=acts and named=named and visible=visible, OF assms(1-6)])
  from distinction show ?thesis by blast
qed

lemma the_ancient_of_days_would_be_the_only_judge_in_daniel_if_receiving_authority_were_excluded:
  fixes ancient son :: "'p"
    and judges :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. judges p \<longrightarrow> p = ancient"
    "son \<noteq> ancient"
  shows "\<not> judges son"
  using assms by blast

lemma daniels_bestowal_of_authority_keeps_the_giver_distinct_from_the_wisdom_through_whom_he_judges:
  fixes father son :: "'p"
    and grants :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and judges :: "'p \<Rightarrow> bool"
  assumes "grants father son"
    "\<forall> a b. grants a b \<longrightarrow> judges b"
    "son \<noteq> father"
  shows "judges son \<and> \<not> (\<forall> p. judges p \<longrightarrow> p = father)"
  using assms by blast

lemma reproof_would_fix_the_formal_source_of_judgment_if_every_reprover_were_that_source:
  fixes spirit :: "'p"
    and reproves suppliesRule :: "'p \<Rightarrow> bool"
  assumes "reproves spirit"
    "\<forall> p. reproves p \<longrightarrow> suppliesRule p"
  shows "suppliesRule spirit"
  using assms by blast

lemma the_spirits_gift_can_explain_freedom_to_reprove_by_removing_fear_in_the_witnesses:
  fixes disciple :: "'p"
    and charity fearless freeToReprove :: "'p \<Rightarrow> bool"
  assumes "charity disciple"
    "\<forall> p. charity p \<longrightarrow> fearless p"
    "\<forall> p. fearless p \<longrightarrow> freeToReprove p"
  shows "fearless disciple \<and> freeToReprove disciple"
  using assms by blast

lemma the_judgment_of_living_and_dead_in_acts_names_an_office_received_by_christ:
  fixes livingOne departed :: "'p"
    and living dead judged :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. living p \<longrightarrow> judged p"
    "\<forall> p. dead p \<longrightarrow> judged p"
    "living livingOne"
    "dead departed"
  shows "judged livingOne \<and> judged departed"
  using assms by blast

lemma if_only_the_rule_itself_could_judge_then_a_created_humanity_would_be_excluded:
  fixes human :: "'n"
    and firstTruth judges :: "'n \<Rightarrow> bool"
  assumes "\<not> firstTruth human"
    "\<forall> n. judges n \<longrightarrow> firstTruth n"
  shows "\<not> judges human"
  using assms by blast

lemma the_one_who_receives_and_lives_by_a_rule_can_exercise_judgment_according_to_it:
  fixes christSoul :: "'n"
    and filled judges isRule :: "'n \<Rightarrow> bool"
  assumes "filled christSoul"
    "\<forall> n. filled n \<longrightarrow> judges n"
    "\<not> isRule christSoul"
  shows "judges christSoul \<and> \<not> (\<forall> n. judges n \<longrightarrow> isRule n)"
  using assms by blast

lemma divine_participation_as_the_only_source_of_beatitude_would_exclude_human_judgment_if_judging_meant_being_that_source:
  fixes humanity :: "'n"
    and source judges :: "'n \<Rightarrow> bool"
  assumes "\<not> source humanity"
    "\<forall> n. judges n \<longrightarrow> source n"
  shows "\<not> judges humanity"
  using assms by blast

lemma leading_someone_to_beatitude_as_head_and_being_the_good_whose_participation_makes_them_blessed_are_distinct:
  fixes god humanity :: "'n"
    and beatifies leads :: "'n \<Rightarrow> bool"
  assumes "beatifies god"
    "\<not> beatifies humanity"
    "leads humanity"
  shows "god \<noteq> humanity \<and> \<not> (\<forall> n. leads n \<longrightarrow> beatifies n)"
  by (rule the_good_in_which_a_soul_participates_and_the_instrument_through_which_it_is_quickened_have_different_roles[where god=god and createdSoul=humanity and makesBlessedByParticipation=beatifies and actsInstrumentally=leads, OF assms(1-3)])

lemma the_divine_prerogative_to_search_hearts_would_exclude_a_human_judge_if_every_knowledge_of_hidden_thoughts_were_underived:
  fixes human :: "'n"
    and judicial underivedSearch :: "'n \<Rightarrow> bool"
  assumes "\<not> underivedSearch human"
    "\<forall> n. judicial n \<longrightarrow> underivedSearch n"
  shows "\<not> judicial human"
  using assms by blast

lemma knowledge_received_by_the_soul_of_christ_can_extend_to_hidden_thoughts_without_being_its_own_first_source:
  fixes soul :: "'n"
    and communicated knowsHearts underived :: "'n \<Rightarrow> bool"
  assumes "communicated soul"
    "\<forall> n. communicated n \<longrightarrow> knowsHearts n"
    "\<not> underived soul"
  shows "knowsHearts soul \<and> \<not> (\<forall> n. knowsHearts n \<longrightarrow> underived n)"
  using assms by blast

lemma the_power_of_judgment_is_ascribed_to_the_son_of_man_on_the_causal_reading_of_john_five:
  fixes christ :: "'p"
    and sonOfMan grantedJudgment :: "'p \<Rightarrow> bool"
  assumes "sonOfMan christ"
    "grantedJudgment christ"
  shows "\<exists> p. sonOfMan p \<and> grantedJudgment p"
  using assms by blast

lemma the_public_visibility_of_the_judge_in_human_form_does_not_grant_the_beatific_vision_to_all_the_judged:
  fixes wicked :: "'p"
    and seesHumanity seesDivinity rejoices :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. seesHumanity p"
    "\<not> rejoices wicked"
    "\<forall> p. seesDivinity p \<longrightarrow> rejoices p"
  shows "(\<forall> p. seesHumanity p) \<and> (\<exists> p. seesHumanity p \<and> \<not> seesDivinity p)"
proof -
  have sight: "seesHumanity wicked" using assms(1) by blast
  have limited: "\<exists> p. seesHumanity p \<and> \<not> seesDivinity p" by (rule the_judges_visible_humanity_need_not_confer_beatific_sight[where wicked=wicked and seesHumanity=seesHumanity and seesDivinity=seesDivinity and rejoices=rejoices, OF sight assms(2,3)])
  from assms(1) limited show ?thesis by blast
qed

lemma inheritance_of_judicial_power_by_royal_title_would_exclude_merit_only_if_the_title_were_exhaustive:
  fixes christ :: "'p"
    and royal meritsJudgment :: "'p \<Rightarrow> bool"
  assumes "royal christ"
    "\<forall> p. royal p \<longrightarrow> \<not> meritsJudgment p"
  shows "\<not> meritsJudgment christ"
  using assms by blast

lemma identifying_the_union_as_a_title_to_office_leaves_the_possibility_of_an_additional_ground_undecided:
  fixes christ :: "'p"
    and fromUnion :: "'p \<Rightarrow> bool"
  assumes "fromUnion christ"
  shows "(\<exists> other. fromUnion christ \<and> other christ) \<and> (\<exists> other. fromUnion christ \<and> \<not> other christ)"
  using assms by blast

lemma the_unmerited_grace_of_headship_excludes_an_extra_meritorious_title_only_if_every_title_has_the_same_ground:
  fixes christ :: "'p"
    and givenHeadship meritsAuthority :: "'p \<Rightarrow> bool"
  assumes "givenHeadship christ"
    "\<forall> p. givenHeadship p \<longrightarrow> \<not> meritsAuthority p"
  shows "\<not> meritsAuthority christ"
  using assms by blast

lemma the_grace_of_headship_supplies_a_title_while_the_award_for_merit_can_supply_another:
  fixes christ :: "'p"
    and fromHeadship merits awarded :: "'p \<Rightarrow> bool"
  assumes "fromHeadship christ"
    "merits christ"
    "\<forall> p. merits p \<longrightarrow> awarded p"
  shows "fromHeadship christ \<and> awarded christ"
  by (rule justice_can_award_judicial_power_by_merit_in_addition_to_a_prior_title[where christ=christ and entitledByUnion=fromHeadship and meritsOffice=merits and possessesOffice=awarded, OF assms(1-3)])

lemma the_gratuitousness_of_habitual_grace_would_exclude_meriting_an_office_if_the_office_and_its_qualifying_grace_were_identical:
  fixes grace office :: "'g"
    and merited :: "'g \<Rightarrow> bool"
  assumes "\<not> merited grace"
    "office = grace"
  shows "\<not> merited office"
  using assms by metis

lemma the_first_grace_perfecting_the_soul_and_an_office_awarded_for_its_act_can_have_different_meritorious_status:
  fixes grace office :: "'g"
    and merited :: "'g \<Rightarrow> bool"
  assumes "\<not> merited grace"
    "merited office"
  shows "grace \<noteq> office \<and> \<not> (\<forall> g. \<not> merited g)"
  using assms by metis

lemma the_innocent_person_previously_judged_is_identified_with_the_future_judge:
  fixes sufferer :: "'p"
    and wronglyJudged futureJudge :: "'p \<Rightarrow> bool"
  assumes "wronglyJudged sufferer \<and> futureJudge sufferer"
  shows "\<exists> p. wronglyJudged p \<and> futureJudge p"
  using assms by blast

end
