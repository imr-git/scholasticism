theory Degrees_Of_Difficulty_And_The_Priority_Of_Endurance_Disputed
  imports The_Habit_Of_Fortitude_And_Its_Proper_Matter_Disputed
begin

lemma augustines_description_of_love_enduring_every_adversity_applies_beyond_the_case_of_mortal_danger:
  fixes adverse mortal enduredForBeloved :: "'d \<Rightarrow> bool"
    and lesser :: "'d"
  assumes "adverse lesser \<and> \<not> mortal lesser"
    "\<forall> d. adverse d \<longrightarrow> enduredForBeloved d"
  shows "\<exists> d. enduredForBeloved d \<and> \<not> mortal d"
  using assms by blast

lemma if_no_other_virtue_moderates_a_particular_fear_the_general_requirement_of_a_mean_assigns_it_to_fortitude:
  fixes moderates :: "'v \<Rightarrow> 'f \<Rightarrow> bool"
    and fortitude :: "'v"
    and lesserFear :: "'f"
  assumes "\<exists> v. moderates v lesserFear"
    "\<forall> v. moderates v lesserFear \<longrightarrow> v = fortitude"
  shows "moderates fortitude lesserFear"
  using assms by metis

lemma excluding_the_greatest_fear_from_virtue_requires_treating_an_extreme_object_as_an_extreme_response:
  fixes extremeObject disorderedResponse fitting :: "'d \<Rightarrow> bool"
    and caseOfFear :: "'d"
  assumes "extremeObject caseOfFear"
    "\<forall> d. extremeObject d \<longrightarrow> disorderedResponse d"
    "\<forall> d. disorderedResponse d \<longrightarrow> \<not> fitting d"
  shows "\<not> fitting caseOfFear"
  using assms by blast

lemma the_loss_of_all_bodily_goods_makes_mortal_danger_a_proper_test_under_andronicuss_description:
  fixes destroysBodilyLife gravestLoss properTest :: "'e \<Rightarrow> bool"
    and death :: "'e"
  assumes "destroysBodilyLife death"
    "\<forall> e. destroysBodilyLife e \<longrightarrow> gravestLoss e"
    "\<forall> e. gravestLoss e \<longrightarrow> properTest e"
  shows "properTest death"
  by (rule the_threat_of_death_falls_under_fortitudes_defense_of_rational_good[where destroysBodilyLife=destroysBodilyLife and gravestBodilyLoss=gravestLoss]) (use assms in auto)+

lemma firmness_in_the_greatest_trials_includes_a_lesser_ability_without_the_converse_following:
  fixes canBear :: "'p \<Rightarrow> 'd \<Rightarrow> bool"
    and noHarderThan :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and exemplar novice :: "'p"
    and lesser greater :: "'d"
  assumes "noHarderThan lesser greater"
    "canBear exemplar greater"
    "\<forall> a b. noHarderThan a b \<longrightarrow> canBear exemplar b \<longrightarrow> canBear exemplar a"
    "canBear novice lesser \<and> \<not> canBear novice greater"
  shows "canBear exemplar lesser \<and> \<not> (\<forall> p. canBear p lesser \<longrightarrow> canBear p greater)"
proof -
  have transfer: "canBear exemplar lesser \<and> canBear exemplar greater"
    by (rule ability_to_hold_firm_at_the_greater_difficulty_can_assist_under_a_lesser_one[where noHarderThan=noHarderThan]) (use assms in auto)+
  from transfer assms(4) show ?thesis by blast
qed

lemma love_of_wealth_can_dispose_someone_to_fear_its_loss_and_thus_gives_liberality_relevant_matter:
  fixes loves :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and deprives :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and appearsHarmful fears :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and impending :: "'e \<Rightarrow> bool"
    and person :: "'p"
    and wealth :: "'g"
    and lossOfWealth :: "'e"
  assumes "loves person wealth"
    "deprives lossOfWealth wealth"
    "impending lossOfWealth"
    "\<forall> p g e. loves p g \<longrightarrow> deprives e g \<longrightarrow> appearsHarmful p e"
    "\<forall> p e. appearsHarmful p e \<longrightarrow> impending e \<longrightarrow> fears p e"
  shows "fears person lossOfWealth"
  by (rule love_disposes_agent_to_fear_loss[where loves=loves and deprives=deprives and appearsHarmful=appearsHarmful and impending=impending and g=wealth]) (use assms in auto)+

lemma great_danger_does_not_make_a_response_excessive_when_the_response_matches_its_rational_measure:
  fixes greatest :: "'d \<Rightarrow> bool"
    and danger :: "'d"
    and actual due :: "nat"
  assumes "greatest danger"
    "actual = due"
  shows "greatest danger \<and> (\<not> actual < due \<and> \<not> due < actual)"
proof -
  have measured: "\<not> actual < due \<and> \<not> due < actual" by (rule agreement_with_measure[THEN iffD1, OF assms(2)])
  from assms(1) measured show ?thesis by (rule conjI)
qed

lemma a_martyrs_constancy_poses_a_counterexample_to_restricting_courage_to_public_war:
  fixes praisedCourage publicWar :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "praisedCourage witness"
    "\<not> publicWar witness"
  shows "\<not> (\<forall> a. praisedCourage a \<longrightarrow> publicWar a)"
  using assms by blast

lemma a_great_civic_act_can_outweigh_a_public_wartime_act_under_the_objections_comparison:
  fixes greaterDeed greaterCourage :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and civic publicAct :: "'a"
  assumes "greaterDeed civic publicAct"
    "\<forall> a b. greaterDeed a b \<longrightarrow> greaterCourage a b"
  shows "greaterCourage civic publicAct"
  using assms by blast

lemma the_inference_from_misuse_of_peace_to_its_lack_of_value_requires_a_rule_about_the_good_itself:
  fixes sometimesMisused worthyEnd :: "'g \<Rightarrow> bool"
    and peace :: "'g"
  assumes "sometimesMisused peace"
    "\<forall> g. sometimesMisused g \<longrightarrow> \<not> worthyEnd g"
  shows "\<not> worthyEnd peace"
  using assms by blast

lemma aristotles_paradigm_of_courage_leaves_room_for_faithful_service_to_a_sick_friend:
  fixes servesFriend facesDanger forVirtuousEnd exemplifiesCourage :: "'a \<Rightarrow> bool"
    and care :: "'a"
  assumes "servesFriend care"
    "facesDanger care"
    "\<forall> a. servesFriend a \<longrightarrow> forVirtuousEnd a"
    "\<forall> a. forVirtuousEnd a \<longrightarrow> facesDanger a \<longrightarrow> exemplifiesCourage a"
  shows "exemplifiesCourage care"
  by (rule care_for_an_ill_friend_can_exemplify_courage_outside_war[where servesFriend=servesFriend and facesMortalDanger=facesDanger and forVirtuousEnd=forVirtuousEnd]) (use assms in auto)+

lemma endurance_for_god_places_the_martyrs_witness_under_the_same_kind_of_moral_constancy:
  fixes witnessForGod enduresOpposition steadfastForGood :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "witnessForGod deed"
    "enduresOpposition deed"
    "\<forall> a. witnessForGod a \<longrightarrow> enduresOpposition a \<longrightarrow> steadfastForGood a"
  shows "steadfastForGood deed"
  using assms by blast

lemma a_civic_office_can_furnish_a_case_of_courage_by_steadfast_adherence_to_a_just_judgment:
  fixes civic preservesJustice seriousOpposition courageous :: "'a \<Rightarrow> bool"
    and ruling :: "'a"
  assumes "civic ruling"
    "preservesJustice ruling \<and> seriousOpposition ruling"
    "\<forall> a. preservesJustice a \<longrightarrow> seriousOpposition a \<longrightarrow> courageous a"
  shows "\<exists> a. civic a \<and> courageous a"
  using assms by blast

lemma misuse_of_public_peace_by_one_person_does_not_cancel_the_good_use_made_by_another:
  fixes misusesPeace usesPeaceWell :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "misusesPeace first"
    "usesPeaceWell second"
  shows "(\<exists> p. misusesPeace p) \<and> \<not> (\<forall> p. \<not> usesPeaceWell p)"
  using assms by blast

lemma giving_priority_to_the_harder_act_supports_the_objection_only_given_its_comparison_of_the_two_acts:
  fixes harder prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and initiative endurance :: "'a"
  assumes "harder initiative endurance"
    "\<forall> a b. harder a b \<longrightarrow> prior a b"
  shows "prior initiative endurance"
  using assms by blast

lemma ranking_courage_by_external_change_presupposes_that_perfection_of_power_tracks_its_effect_on_another:
  fixes moreExternal morePerfect :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and initiative endurance :: "'a"
  assumes "moreExternal initiative endurance"
    "\<forall> a b. moreExternal a b \<longrightarrow> morePerfect a b"
  shows "morePerfect initiative endurance"
  using assms by blast

lemma a_comparison_by_opposition_to_fear_requires_an_additional_link_from_greater_opposition_to_priority:
  fixes moreOpposed prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and initiative endurance :: "'a"
  assumes "moreOpposed initiative endurance"
    "\<forall> a b. moreOpposed a b \<longrightarrow> prior a b"
  shows "prior initiative endurance"
  using assms by blast

lemma the_pressure_which_intensifies_fear_accounts_for_the_priority_of_endurance_in_aristotles_comparison:
  fixes checksFear intensifiedUnderDanger principalAct :: "'a \<Rightarrow> bool"
    and endurance :: "'a"
  assumes "checksFear endurance"
    "intensifiedUnderDanger endurance"
    "\<forall> a. checksFear a \<longrightarrow> intensifiedUnderDanger a \<longrightarrow> principalAct a"
  shows "principalAct endurance"
  by (rule the_pressure_of_danger_explains_the_priority_of_endurance[where checksFear=checksFear and increasedByDanger=intensifiedUnderDanger]) (use assms in auto)+

lemma present_and_prolonged_difficulty_supply_distinct_grounds_for_the_comparison_with_a_sudden_impulse:
  fixes sudden present sustained :: "nat"
  assumes "sudden < present"
    "present \<le> sustained"
  shows "sudden < sustained"
  using assms by arith

lemma a_person_can_undergo_a_bodily_affection_while_actively_maintaining_the_good_of_reason:
  fixes suffersBodilyPain choosesReasonedGood :: "'a \<Rightarrow> bool"
    and endurance :: "'a"
  assumes "suffersBodilyPain endurance"
    "choosesReasonedGood endurance"
  shows "\<not> (\<forall> a. suffersBodilyPain a \<longrightarrow> \<not> choosesReasonedGood a)"
  by (rule bodily_pain_can_coexist_with_adherence_to_a_virtuous_good[where endurance=endurance]) (use assms in auto)+

lemma the_absence_of_fear_under_a_present_burden_differs_from_its_absence_in_anticipation:
  fixes fears presentCause :: "'a \<Rightarrow> bool"
    and endurance anticipation :: "'a"
  assumes "\<not> fears endurance \<and> \<not> fears anticipation"
    "presentCause endurance"
    "\<not> presentCause anticipation"
  shows "(\<not> fears endurance \<and> \<not> fears anticipation) \<and> endurance \<noteq> anticipation"
  using assms by metis

end
