theory Lombard_Resurrection_Memory_And_Suffrages_Arguments
  imports Lombard_Mixed_Worship_Affinity_And_Sponsorship_Arguments
begin

lemma the_voice_that_raises_everyone_does_not_assign_everyone_the_same_end:
  fixes just unjust :: "'person"
    and hears rises toLife :: "'person \<Rightarrow> bool"
  assumes call: "\<forall>p. hears p"
    and power: "\<forall>p. hears p \<longrightarrow> rises p"
    and life: "toLife just"
    and judicial: "\<not> toLife unjust"
  shows "(\<forall>p. rises p) \<and> (\<exists>p. rises p \<and> toLife p) \<and> (\<exists>p. rises p \<and> \<not> toLife p)"
  using assms by metis

lemma remembered_misery_can_explain_praise_without_renewing_the_affliction:
  fixes saint :: "'person"
    and celebratesMercy recallsMisery blessed afflicted :: "'person \<Rightarrow> bool"
  assumes praise: "celebratesMercy saint"
    and memory: "\<forall>p. celebratesMercy p \<longrightarrow> recallsMisery p"
    and glory: "blessed saint"
    and peace: "\<forall>p. blessed p \<longrightarrow> \<not> afflicted p"
  shows "recallsMisery saint \<and> \<not> afflicted saint"
  using assms by metis

lemma universal_incorruption_does_not_require_universal_impassibility:
  fixes unjust :: "'person"
    and incorrupt suffers impassible :: "'person \<Rightarrow> bool"
  assumes integrity: "\<forall>p. incorrupt p"
    and punishment: "suffers unjust"
    and meaning: "\<forall>p. impassible p \<longrightarrow> \<not> suffers p"
  shows "\<exists>p. incorrupt p \<and> \<not> impassible p"
  using assms by metis

lemma a_common_mature_age_is_consistent_with_distinct_bodily_measures:
  fixes one another :: "'person"
    and age ownMeasure restoredMeasure :: "'person \<Rightarrow> nat"
  assumes sameAge: "age one = age another"
    and personal: "\<forall>p. restoredMeasure p = ownMeasure p"
    and difference: "ownMeasure one \<noteq> ownMeasure another"
  shows "age one = age another \<and> restoredMeasure one \<noteq> restoredMeasure another"
  using assms by metis

lemma a_subject_that_suffers_and_endures_refutes_the_inference_from_suffering_to_destruction:
  fixes soul :: "'subject"
    and suffers dies :: "'subject \<Rightarrow> bool"
  assumes pain: "suffers soul"
    and endures: "\<not> dies soul"
  shows "\<not> (\<forall>x. suffers x \<longrightarrow> dies x)"
  using assms by metis

lemma the_place_and_time_of_death_do_not_restrict_the_universal_resurrection_premise:
  fixes child :: "'person"
    and diedBeforeBirth died rises :: "'person \<Rightarrow> bool"
  assumes caseGiven: "diedBeforeBirth child"
    and inclusion: "\<forall>p. diedBeforeBirth p \<longrightarrow> died p"
    and resurrection: "\<forall>p. died p \<longrightarrow> rises p"
  shows "\<exists>p. diedBeforeBirth p \<and> rises p"
  using assms by metis

lemma resurrection_brings_a_greater_joy_than_the_already_joyful_intermediate_state:
  fixes intermediate risen :: "'stage"
    and joy :: "'stage \<Rightarrow> nat"
  assumes alreadyJoyful: "0 < joy intermediate"
    and augmentation: "joy intermediate < joy risen"
  shows "0 < joy risen \<and> joy intermediate \<noteq> joy risen"
using assms by auto

lemma honorable_burial_is_a_good_work_without_being_the_cause_of_the_departeds_release:
  fixes burial :: "'act"
    and honorsBody goodWork relievesDead :: "'act \<Rightarrow> bool"
  assumes care: "honorsBody burial"
    and piety: "\<forall>a. honorsBody a \<longrightarrow> goodWork a"
    and limit: "\<not> relievesDead burial"
  shows "\<exists>a. goodWork a \<and> \<not> relievesDead a"
  using assms by metis

lemma two_different_suffrages_can_contribute_to_one_and_the_same_effect:
  fixes common particular :: "'prayer"
    and release :: "'benefit"
    and helps :: "'prayer \<Rightarrow> 'benefit \<Rightarrow> bool"
  assumes different: "common \<noteq> particular"
    and communal: "helps common release"
    and additional: "helps particular release"
  shows "\<not> (\<forall>p q b. helps p b \<longrightarrow> helps q b \<longrightarrow> p = q)"
  using assms by metis

lemma presenting_a_petition_to_the_all_knowing_does_not_supply_previously_missing_information:
  fixes prayer :: "'petition"
    and presented alreadyKnown firstInforms :: "'petition \<Rightarrow> bool"
  assumes ministry: "presented prayer"
    and knowledge: "\<forall>p. alreadyKnown p"
    and information: "\<forall>p. firstInforms p \<longrightarrow> \<not> alreadyKnown p"
  shows "presented prayer \<and> \<not> firstInforms prayer"
  using assms by metis

lemma the_figurative_midnight_reading_leaves_the_literal_hour_undetermined:
  fixes midnight daytime :: "'hour"
    and unexpected :: "'hour \<Rightarrow> bool"
  assumes different: "midnight \<noteq> daytime"
    and dark: "unexpected midnight"
    and day: "unexpected daytime"
  shows "\<not> (\<forall>h. unexpected h \<longrightarrow> h = midnight) \<and> (\<exists>h. h = midnight \<and> unexpected h)"
  using assms by metis

lemma disclosure_of_a_petitions_outcome_does_not_always_make_the_outcome_a_grant:
  fixes refused :: "'petition"
    and outcomeRevealed granted heardBroadly :: "'petition \<Rightarrow> bool"
  assumes disclosure: "outcomeRevealed refused"
    and refusal: "\<not> granted refused"
    and usage: "\<forall>p. outcomeRevealed p \<longrightarrow> heardBroadly p"
  shows "(\<exists>p. heardBroadly p \<and> \<not> granted p) \<and> \<not> (\<forall>p. heardBroadly p \<longrightarrow> granted p)"
  using assms by metis

lemma aid_received_after_death_can_depend_wholly_on_an_eligibility_acquired_during_life:
  fixes recipient excluded :: "'person"
    and prayer :: "'gift"
    and offered benefits :: "'gift \<Rightarrow> 'person \<Rightarrow> bool"
    and qualifiedInLife earnedAfterDeath :: "'person \<Rightarrow> bool"
  assumes petition: "offered prayer recipient"
    and offeredForBoth: "offered prayer excluded"
    and result: "benefits prayer recipient"
    and limit: "\<forall>g p. benefits g p \<longrightarrow> qualifiedInLife p"
    and unqualified: "\<not> qualifiedInLife excluded"
    and endOfMerit: "\<forall>p. \<not> earnedAfterDeath p"
  shows "qualifiedInLife recipient \<and> \<not> earnedAfterDeath recipient \<and> \<not> benefits prayer excluded \<and> (\<exists>g p. offered g p \<and> \<not> benefits g p) \<and> (\<exists>g p. offered g p \<and> benefits g p)"
  using assms by metis

lemma those_alive_at_the_last_summons_can_share_in_a_universal_resurrection_if_they_die_in_the_rapture:
  fixes living earlierDead dies rises :: "'person \<Rightarrow> bool"
  assumes situations: "\<forall>p. living p \<or> earlierDead p"
    and during: "\<forall>p. living p \<longrightarrow> dies p"
    and previous: "\<forall>p. earlierDead p \<longrightarrow> dies p"
    and revival: "\<forall>p. dies p \<longrightarrow> rises p"
  shows "\<forall>p. dies p \<and> rises p"
  using assms by metis

lemma the_rich_mans_report_excludes_universal_insensibility_before_the_last_judgment:
  fixes richMan :: "'soul"
    and departed feelsPain aware :: "'soul \<Rightarrow> bool"
  assumes death: "departed richMan"
    and torment: "feelsPain richMan"
    and affect: "\<forall>p. feelsPain p \<longrightarrow> aware p"
  shows "(\<exists>p. departed p \<and> aware p) \<and> \<not> (\<forall>p. departed p \<longrightarrow> \<not> aware p)"
  using assms by metis

lemma calling_a_risen_body_spiritual_does_not_reclassify_it_as_an_incorporeal_spirit:
  fixes risen :: "'reality"
    and body incorporeal freeOfBurdens calledSpiritual :: "'reality \<Rightarrow> bool"
  assumes corporeal: "body risen"
    and glorified: "freeOfBurdens risen"
    and description: "\<forall>x. body x \<longrightarrow> freeOfBurdens x \<longrightarrow> calledSpiritual x"
    and exclusion: "\<forall>x. body x \<longrightarrow> \<not> incorporeal x"
  shows "calledSpiritual risen \<and> \<not> incorporeal risen \<and> \<not> (\<forall>x. calledSpiritual x \<longrightarrow> incorporeal x)"
  using assms by metis

lemma the_end_of_earthly_suffrages_need_not_exclude_the_intercession_of_the_heavenly_church:
  fixes heavenly :: "'prayer"
    and earthly offered helps :: "'prayer \<Rightarrow> bool"
  assumes noEarthly: "\<forall>p. earthly p \<longrightarrow> \<not> offered p"
    and saints: "offered heavenly"
    and aid: "helps heavenly"
  shows "\<not> earthly heavenly \<and> (\<exists>p. offered p \<and> helps p) \<and> \<not> (\<forall>p. offered p \<longrightarrow> earthly p)"
  using assms by metis

lemma recall_of_all_deeds_in_conscience_excludes_an_unseen_deed_at_the_manifestation:
  fixes own recalled manifested :: "'person \<Rightarrow> 'deed \<Rightarrow> bool"
  assumes allDeeds: "\<forall>p a. own p a \<longrightarrow> recalled p a"
    and manifestation: "\<forall>p a. recalled p a \<longrightarrow> manifested p a"
  shows "(\<forall>p a. own p a \<longrightarrow> manifested p a) \<and> \<not> (\<exists>p a. own p a \<and> \<not> manifested p a)"
  using assms by metis

lemma a_suffrage_offered_for_all_can_console_the_living_even_where_it_cannot_relieve_the_dead:
  fixes middle hardened :: "'person"
    and offeredFor canReceiveAid relieved comfortsLiving :: "'person \<Rightarrow> bool"
  assumes both: "offeredFor middle \<and> offeredFor hardened"
    and eligible: "canReceiveAid middle"
    and exclusion: "\<not> canReceiveAid hardened"
    and aid: "\<forall>p. offeredFor p \<longrightarrow> canReceiveAid p \<longrightarrow> relieved p"
    and requiresEligibility: "\<forall>p. relieved p \<longrightarrow> canReceiveAid p"
    and consolation: "\<forall>p. offeredFor p \<longrightarrow> \<not> canReceiveAid p \<longrightarrow> comfortsLiving p"
  shows "relieved middle \<and> (\<not> relieved hardened \<and> comfortsLiving hardened) \<and> \<not> (\<forall>p. offeredFor p \<longrightarrow> relieved p)"
  using assms by metis

lemma petition_and_consultation_refer_different_temporal_needs_to_god_without_increasing_divine_knowledge:
  fixes petition consultation :: "'request"
    and presented alreadyKnown firstInforms asksForBenefit seeksDirection referredToGod :: "'request \<Rightarrow> bool"
  assumes first: "presented petition"
    and second: "presented consultation"
    and known: "\<forall>r. alreadyKnown r"
    and novelty: "\<forall>r. firstInforms r \<longrightarrow> \<not> alreadyKnown r"
    and benefit: "asksForBenefit petition"
    and direction: "seeksDirection consultation"
    and reference: "\<forall>r. asksForBenefit r \<or> seeksDirection r \<longrightarrow> referredToGod r"
  shows "(referredToGod petition \<and> \<not> firstInforms petition) \<and> (referredToGod consultation \<and> \<not> firstInforms consultation)"
proof -
 have firstKnown: "\<not> firstInforms petition" using presenting_a_petition_to_the_all_knowing_does_not_supply_previously_missing_information[where prayer=petition and presented=presented and alreadyKnown=alreadyKnown and firstInforms=firstInforms, OF first known novelty] by blast
 have secondKnown: "\<not> firstInforms consultation" using presenting_a_petition_to_the_all_knowing_does_not_supply_previously_missing_information[where prayer=consultation and presented=presented and alreadyKnown=alreadyKnown and firstInforms=firstInforms, OF second known novelty] by blast
 show ?thesis using firstKnown secondKnown reference benefit direction by blast
qed

lemma the_disputed_created_or_christological_speaker_of_the_last_summons_does_not_alter_the_effect_under_either_reading:
  fixes call :: "'summons"
    and christological angelic effective manifest :: "'summons \<Rightarrow> bool"
  assumes readings: "christological call \<or> angelic call"
    and first: "\<forall>s. christological s \<longrightarrow> effective s"
    and second: "\<forall>s. angelic s \<longrightarrow> effective s"
    and sign: "\<forall>s. effective s \<longrightarrow> manifest s"
  shows "effective call \<and> manifest call"
  using assms by metis

lemma the_days_disclosure_of_conscience_and_the_crys_unexpectedness_can_both_belong_to_the_same_advent:
  fixes advent :: "'event"
    and unexpected discloses consideredMidnight calledDay :: "'event \<Rightarrow> bool"
  assumes hour: "unexpected advent"
    and exposure: "discloses advent"
    and midnightReading: "\<forall>e. unexpected e \<longrightarrow> consideredMidnight e"
    and dayReading: "\<forall>e. discloses e \<longrightarrow> calledDay e"
  shows "consideredMidnight advent \<and> calledDay advent"
  using assms by metis

lemma recall_of_ones_own_pardoned_deeds_does_not_by_itself_entail_disclosure_of_each_such_deed_to_every_other_person:
  fixes owner other :: "'person"
    and deed :: "'deed"
    and recalls publiclyKnows :: "'person \<Rightarrow> 'deed \<Rightarrow> bool"
    and pardoned :: "'deed \<Rightarrow> bool"
  assumes conscience: "recalls owner deed"
    and remitted: "pardoned deed"
    and testCase: "\<not> publiclyKnows other deed"
  shows "(\<exists>d. pardoned d \<and> recalls owner d) \<and> \<not> (\<forall>p d. recalls p d \<longrightarrow> (\<forall>q. publiclyKnows q d))"
  using assms by metis

lemma ambroses_momentary_death_and_jeromes_immediate_change_agree_on_immortality_while_disagreeing_about_the_interval:
  fixes throughDeath withoutDeath :: "'reading"
    and immortal diedFirst :: "'reading \<Rightarrow> bool"
  assumes ambrose: "immortal throughDeath \<and> diedFirst throughDeath"
    and jerome: "immortal withoutDeath \<and> \<not> diedFirst withoutDeath"
  shows "(immortal throughDeath \<and> immortal withoutDeath) \<and> \<not> (\<forall>r. immortal r \<longrightarrow> diedFirst r) \<and> \<not> (\<forall>r. immortal r \<longrightarrow> \<not> diedFirst r)"
proof -
 have limits: "\<not> (\<forall>r. immortal r \<longrightarrow> diedFirst r) \<and> \<not> (\<forall>r. immortal r \<longrightarrow> \<not> diedFirst r)"
  by (rule immortality_of_survivors_does_not_decide_intervening_death[where instantDeath=throughDeath and immediateChange=withoutDeath and immortal=immortal and diesFirst=diedFirst, OF ambrose jerome])
 show ?thesis using limits ambrose jerome by blast
qed

lemma restoration_to_the_same_developmental_age_does_not_reduce_every_body_to_christs_individual_stature:
  fixes taller christ :: "'person"
    and age individual restored :: "'person \<Rightarrow> nat"
  assumes commonAge: "age taller = age christ"
    and integrity: "\<forall>p. restored p = individual p"
    and different: "individual taller \<noteq> individual christ"
  shows "(age taller = age christ \<and> restored taller \<noteq> restored christ) \<and> \<not> (\<forall>p. restored p = restored christ)"
proof -
 have personal: "age taller = age christ \<and> restored taller \<noteq> restored christ"
  by (rule a_common_mature_age_is_consistent_with_distinct_bodily_measures[where one=taller and another=christ and age=age and ownMeasure=individual and restoredMeasure=restored, OF commonAge integrity different])
 show ?thesis using personal by blast
qed

lemma permuting_the_material_of_a_recast_statue_preserves_which_parts_are_filled_without_requiring_each_piece_to_return_to_its_old_place:
  fixes before after :: "'piece \<Rightarrow> 'part"
    and redistribute :: "'piece \<Rightarrow> 'piece"
  assumes placement: "\<forall>p. after (redistribute p) = before p"
    and onto: "\<forall>q. \<exists>p. redistribute p = q"
  shows "\<forall>site. (\<exists>p. before p = site) \<longleftrightarrow> (\<exists>q. after q = site)"
  using assms by metis

lemma the_incorporeal_souls_present_relation_to_a_body_rules_out_a_blanket_impossibility_of_bodily_affection_of_a_spirit:
  fixes human :: "'soul"
    and livingBody :: "'body"
    and incorporeal :: "'soul \<Rightarrow> bool"
    and corporeal :: "'body \<Rightarrow> bool"
    and boundTo :: "'soul \<Rightarrow> 'body \<Rightarrow> bool"
  assumes soul: "incorporeal human"
    and body: "corporeal livingBody"
    and union: "boundTo human livingBody"
  shows "\<not> (\<forall>s b. incorporeal s \<longrightarrow> corporeal b \<longrightarrow> \<not> boundTo s b) \<and> (\<exists>s b. incorporeal s \<and> corporeal b \<and> boundTo s b)"
  using assms by metis

lemma the_bodylike_appearance_in_a_dream_does_not_require_that_the_departed_soul_itself_be_a_body:
  fixes dreamingSoul :: "'subject"
    and seemsToWalk hasBodilyLikeness isBody :: "'subject \<Rightarrow> bool"
  assumes dream: "seemsToWalk dreamingSoul"
    and phenomenon: "\<forall>s. seemsToWalk s \<longrightarrow> hasBodilyLikeness s"
    and immaterial: "\<not> isBody dreamingSoul"
  shows "hasBodilyLikeness dreamingSoul \<and> \<not> (\<forall>s. hasBodilyLikeness s \<longrightarrow> isBody s)"
  using assms by metis

lemma unsettled_evidence_about_the_beginning_of_life_does_not_defeat_the_conditional_from_personal_death_to_resurrection:
  fixes person :: "'person"
    and lived died rises :: "'person \<Rightarrow> bool"
  assumes deathPresupposesLife: "\<forall>p. died p \<longrightarrow> lived p"
    and universality: "\<forall>p. died p \<longrightarrow> rises p"
  shows "died person \<longrightarrow> lived person \<and> rises person"
  using assms by metis

lemma the_temporal_and_moral_readings_of_living_and_dead_both_include_the_whole_class_to_be_judged:
  fixes aliveAtAdvent deadBefore just unjust reachesJudgment :: "'person \<Rightarrow> bool"
  assumes temporal: "\<forall>p. aliveAtAdvent p \<or> deadBefore p"
    and moral: "\<forall>p. just p \<or> unjust p"
    and present: "\<forall>p. aliveAtAdvent p \<longrightarrow> reachesJudgment p"
    and departed: "\<forall>p. deadBefore p \<longrightarrow> reachesJudgment p"
  shows "\<forall>p. reachesJudgment p \<and> (just p \<or> unjust p)"
  using assms by metis

lemma a_shared_bodily_configuration_does_not_identify_two_living_persons_as_one_subject_of_resurrection:
  fixes first second :: "'person"
    and configuration :: "'person \<Rightarrow> 'configuration"
    and rises :: "'person \<Rightarrow> bool"
  assumes distinctPersons: "first \<noteq> second"
    and reported: "configuration first = configuration second"
    and firstLife: "rises first"
    and secondLife: "rises second"
  shows "(\<exists>p q. p \<noteq> q \<and> rises p \<and> rises q) \<and> \<not> (\<forall>p q. configuration p = configuration q \<longrightarrow> p = q)"
  using assms by metis

lemma augustines_distinction_of_recipients_yields_different_uses_for_one_communitys_prayers_for_the_departed:
  fixes saint middleGood middleBad excluded :: "'person"
    and needsRelease fullRelease mitigated helped :: "'person \<Rightarrow> bool"
  assumes saintly: "\<not> needsRelease saint"
    and former: "fullRelease middleGood"
    and latter: "mitigated middleBad"
    and fullAid: "\<forall>p. fullRelease p \<longrightarrow> helped p"
    and lesserAid: "\<forall>p. mitigated p \<longrightarrow> helped p"
    and excludedCase: "\<not> helped excluded"
  shows "(helped middleGood \<and> helped middleBad) \<and> \<not> needsRelease saint \<and> \<not> (\<forall>p. helped p)"
  using assms by metis

lemma the_rich_man_and_lazarus_refute_an_inference_from_splendid_obsequies_to_a_better_posthumous_reception:
  fixes rich poor :: "'person"
    and honoredFuneral favorableReception :: "'person \<Rightarrow> bool"
  assumes pomp: "honoredFuneral rich"
    and adverse: "\<not> favorableReception rich"
    and poverty: "\<not> honoredFuneral poor"
    and angels: "favorableReception poor"
  shows "\<not> (\<forall>p. honoredFuneral p \<longrightarrow> favorableReception p) \<and> \<not> (\<forall>p. favorableReception p \<longrightarrow> honoredFuneral p)"
  using assms by metis

lemma several_suffrages_can_share_one_effect_while_an_alternative_account_distinguishes_speed_from_fullness:
  fixes common special :: "'prayer"
    and release :: "'benefit"
    and wealthy poor :: "'person"
    and contributes :: "'prayer \<Rightarrow> 'benefit \<Rightarrow> bool"
    and delay fullness :: "'person \<Rightarrow> nat"
  assumes distinctPrayers: "common \<noteq> special"
    and community: "contributes common release"
    and particular: "contributes special release"
    and speed: "delay wealthy \<noteq> delay poor"
    and sameFullness: "fullness wealthy = fullness poor"
  shows "\<not> (\<forall>p q b. contributes p b \<longrightarrow> contributes q b \<longrightarrow> p = q) \<and> \<not> (\<forall>p q. fullness p = fullness q \<longrightarrow> delay p = delay q)"
proof -
 have causes: "\<not> (\<forall>p q b. contributes p b \<longrightarrow> contributes q b \<longrightarrow> p = q)"
  by (rule two_different_suffrages_can_contribute_to_one_and_the_same_effect[where common=common and particular=special and release=release and helps=contributes, OF distinctPrayers community particular])
 have timing: "\<not> (\<forall>p q. fullness p = fullness q \<longrightarrow> delay p = delay q)"
  by (rule speed_of_release_can_differ_while_fullness_is_equal[where wealthy=wealthy and poor=poor and delay=delay and fullness=fullness, OF speed sameFullness])
 show ?thesis using causes timing by blast
qed

lemma the_saints_desire_to_have_a_petition_fulfilled_is_limited_by_the_divine_will_they_come_to_know:
  fixes refused :: "'petition"
    and disclosed willFulfil saintWills heardBroadly :: "'petition \<Rightarrow> bool"
  assumes news: "disclosed refused"
    and negative: "\<not> willFulfil refused"
    and usage: "\<forall>p. disclosed p \<longrightarrow> heardBroadly p"
    and agreement: "\<forall>p. saintWills p \<longrightarrow> willFulfil p"
  shows "(heardBroadly refused \<and> \<not> saintWills refused) \<and> \<not> (\<forall>p. heardBroadly p \<longrightarrow> willFulfil p)"
proof -
 have hearing: "(\<exists>p. heardBroadly p \<and> \<not> willFulfil p) \<and> \<not> (\<forall>p. heardBroadly p \<longrightarrow> willFulfil p)"
  by (rule disclosure_of_a_petitions_outcome_does_not_always_make_the_outcome_a_grant[where refused=refused and outcomeRevealed=disclosed and granted=willFulfil and heardBroadly=heardBroadly, OF news negative usage])
 show ?thesis using hearing usage news negative agreement by blast
qed

lemma mitigation_by_suffrage_in_the_moderately_bad_case_is_an_instance_of_mercy_below_desert:
  fixes recipient :: "'person"
    and penalty desert :: "'person \<Rightarrow> nat"
    and aided :: "'person \<Rightarrow> bool"
  assumes benefit: "aided recipient"
    and mitigation: "\<forall>p. aided p \<longrightarrow> penalty p < desert p"
  shows "(aided recipient \<and> penalty recipient < desert recipient) \<and> \<not> (\<forall>p. aided p \<longrightarrow> penalty p = desert p)"
proof -
  have reduction: "penalty recipient < desert recipient"
    using mitigation[rule_format, OF benefit] .
  have unequal: "penalty recipient \<noteq> desert recipient" by (rule less_imp_neq[OF reduction])
  have notAll: "\<not> (\<forall>p. aided p \<longrightarrow> penalty p = desert p)"
  proof
    assume eq: "\<forall>p. aided p \<longrightarrow> penalty p = desert p"
    from unequal eq[rule_format, OF benefit] show False by contradiction
  qed
  show ?thesis by (rule conjI[OF conjI[OF benefit reduction] notAll])
qed

lemma rising_in_ones_own_flesh_and_certainty_of_punishment_leave_a_former_bodily_defect_undetermined:
  fixes retained repaired :: "'description"
    and ownFlesh punished oldDefect :: "'description \<Rightarrow> bool"
  assumes sameFlesh: "ownFlesh retained \<and> ownFlesh repaired"
    and sameSentence: "punished retained \<and> punished repaired"
    and difference: "oldDefect retained \<and> \<not> oldDefect repaired"
  shows "(\<exists>d. ownFlesh d \<and> punished d \<and> oldDefect d) \<and> (\<exists>d. ownFlesh d \<and> punished d \<and> \<not> oldDefect d) \<and> \<not> (\<forall>d. ownFlesh d \<longrightarrow> punished d \<longrightarrow> oldDefect d) \<and> \<not> (\<forall>d. ownFlesh d \<longrightarrow> punished d \<longrightarrow> \<not> oldDefect d)"
  using assms by blast

lemma everlasting_pain_without_bodily_dissolution_distinguishes_two_senses_of_incorruption:
  fixes sufferer :: "'subject"
    and feelsPain dies wholeInHealth :: "'subject \<Rightarrow> bool"
  assumes pain: "feelsPain sufferer"
    and endurance: "\<not> dies sufferer"
    and injury: "\<forall>x. feelsPain x \<longrightarrow> \<not> wholeInHealth x"
  shows "(\<not> dies sufferer \<and> \<not> wholeInHealth sufferer) \<and> \<not> (\<forall>x. \<not> dies x \<longrightarrow> wholeInHealth x) \<and> \<not> (\<forall>x. feelsPain x \<longrightarrow> dies x)"
proof -
 have destruction: "\<not> (\<forall>x. feelsPain x \<longrightarrow> dies x)"
   by (rule a_subject_that_suffers_and_endures_refutes_the_inference_from_suffering_to_destruction[where soul=sufferer and suffers=feelsPain and dies=dies, OF pain endurance])
 show ?thesis using pain endurance injury destruction by blast
qed

lemma the_same_fire_can_be_affirmed_on_either_hypothesis_about_demonic_embodiment:
  fixes embodied bare :: "'account"
    and fire :: "'fire"
    and hasDemonicBody :: "'account \<Rightarrow> bool"
    and humanFire demonicFire :: "'account \<Rightarrow> 'fire"
  assumes first: "hasDemonicBody embodied"
    and second: "\<not> hasDemonicBody bare"
    and commonHuman: "\<forall>a. humanFire a = fire"
    and aerial: "\<forall>a. hasDemonicBody a \<longrightarrow> demonicFire a = fire"
    and spiritual: "\<forall>a. \<not> hasDemonicBody a \<longrightarrow> demonicFire a = fire"
  shows "(\<forall>a. humanFire a = demonicFire a) \<and> \<not> (\<forall>a. humanFire a = demonicFire a \<longrightarrow> hasDemonicBody a) \<and> \<not> (\<forall>a. humanFire a = demonicFire a \<longrightarrow> \<not> hasDemonicBody a)"
  using assms by metis

lemma a_spirit_bound_to_corporeal_fire_for_punishment_need_not_give_life_to_the_fire:
  fixes soul demon :: "'spirit"
    and body fire :: "'matter"
    and incorporeal :: "'spirit \<Rightarrow> bool"
    and corporeal :: "'matter \<Rightarrow> bool"
    and boundTo animates suffersFrom :: "'spirit \<Rightarrow> 'matter \<Rightarrow> bool"
  assumes human: "incorporeal soul"
    and physical: "corporeal body"
    and union: "boundTo soul body"
    and living: "animates soul body"
    and adheres: "boundTo demon fire"
    and penalty: "suffersFrom demon fire"
    and inanimate: "\<not> animates demon fire"
  shows "\<not> (\<forall>x y. incorporeal x \<longrightarrow> corporeal y \<longrightarrow> \<not> boundTo x y) \<and> (boundTo soul body \<and> animates soul body) \<and> (suffersFrom demon fire \<and> \<not> animates demon fire) \<and> \<not> (\<forall>x y. boundTo x y \<longrightarrow> animates x y)"
proof -
 have possible: "\<not> (\<forall>x y. incorporeal x \<longrightarrow> corporeal y \<longrightarrow> \<not> boundTo x y)"
   using the_incorporeal_souls_present_relation_to_a_body_rules_out_a_blanket_impossibility_of_bodily_affection_of_a_spirit[where human=soul and livingBody=body and incorporeal=incorporeal and corporeal=corporeal and boundTo=boundTo, OF human physical union] by blast
 show ?thesis using possible union living penalty inanimate adheres by blast
qed

lemma certainty_that_eternal_fire_is_revealed_does_not_by_itself_supply_knowledge_of_its_location_or_kind:
  fixes hearer :: "'person"
    and knowsFire knowsLocation knowsKind specialDisclosure :: "'person \<Rightarrow> bool"
  assumes testimony: "knowsFire hearer"
    and ordinary: "\<not> specialDisclosure hearer"
    and place: "\<forall>p. knowsLocation p \<longrightarrow> specialDisclosure p"
    and kind: "\<forall>p. knowsKind p \<longrightarrow> specialDisclosure p"
  shows "(knowsFire hearer \<and> \<not> knowsLocation hearer \<and> \<not> knowsKind hearer) \<and> \<not> (\<forall>p. knowsFire p \<longrightarrow> knowsLocation p) \<and> \<not> (\<forall>p. knowsFire p \<longrightarrow> knowsKind p)"
  using assms by blast

lemma the_promise_to_the_thief_and_the_rich_mans_report_supply_two_cases_of_awareness_before_resurrection:
  fixes richMan thief :: "'soul"
    and departed feelsPain aware rejoices beforeResurrection :: "'soul \<Rightarrow> bool"
  assumes death: "departed richMan"
    and torment: "feelsPain richMan"
    and affect: "\<forall>p. feelsPain p \<longrightarrow> aware p"
    and promise: "rejoices thief"
    and paradise: "\<forall>p. rejoices p \<longrightarrow> aware p"
    and timing: "beforeResurrection richMan \<and> beforeResurrection thief"
  shows "(\<exists>p. departed p \<and> aware p) \<and> (beforeResurrection richMan \<and> feelsPain richMan \<and> aware richMan) \<and> (beforeResurrection thief \<and> rejoices thief \<and> aware thief)"
proof -
 have prior: "\<exists>p. departed p \<and> aware p"
   using the_rich_mans_report_excludes_universal_insensibility_before_the_last_judgment[where richMan=richMan and departed=departed and feelsPain=feelsPain and aware=aware, OF death torment affect] by blast
 show ?thesis using prior torment affect promise paradise timing by blast
qed

lemma placing_today_with_the_promise_to_the_thief_changes_whether_its_fulfillment_is_due_before_resurrection:
  fixes immediate deferred :: "'reading"
    and speaksToday fulfillsToday futureOnly :: "'reading \<Rightarrow> bool"
  assumes utterance: "speaksToday immediate \<and> speaksToday deferred"
    and immediacy: "fulfillsToday immediate"
    and delay: "futureOnly deferred"
    and exclusive: "\<forall>r. futureOnly r \<longrightarrow> \<not> fulfillsToday r"
  shows "(speaksToday immediate \<and> fulfillsToday immediate) \<and> (speaksToday deferred \<and> \<not> fulfillsToday deferred) \<and> \<not> (\<forall>r. speaksToday r \<longrightarrow> fulfillsToday r) \<and> \<not> futureOnly immediate"
  using assms by blast

lemma the_present_joy_of_one_who_remembers_sorrow_refutes_the_necessity_of_renewed_pain:
  fixes subject :: "'person"
    and past now :: "'occasion"
    and sorrow joy :: "'person \<Rightarrow> 'occasion \<Rightarrow> bool"
    and recalls :: "'person \<Rightarrow> 'occasion \<Rightarrow> 'occasion \<Rightarrow> bool"
  assumes thenSad: "sorrow subject past"
    and nowGlad: "joy subject now"
    and remembrance: "recalls subject now past"
    and presentCase: "\<not> sorrow subject now"
  shows "(past \<noteq> now \<and> recalls subject now past \<and> joy subject now) \<and> \<not> (\<forall>p t u. recalls p t u \<longrightarrow> sorrow p u \<longrightarrow> sorrow p t)"
  using assms by metis

lemma recalling_the_misery_from_which_one_was_freed_can_give_the_blessed_a_further_reason_for_gratitude:
  fixes saint :: "'person"
    and praises remembers blessed afflicted freed recognizesMercy hasReasonForThanks :: "'person \<Rightarrow> bool"
  assumes praise: "praises saint"
    and object: "\<forall>p. praises p \<longrightarrow> remembers p"
    and beatitude: "blessed saint"
    and peace: "\<forall>p. blessed p \<longrightarrow> \<not> afflicted p"
    and deliverance: "freed saint"
    and comparison: "\<forall>p. remembers p \<longrightarrow> freed p \<longrightarrow> recognizesMercy p"
    and gratitude: "\<forall>p. recognizesMercy p \<longrightarrow> hasReasonForThanks p"
  shows "(remembers saint \<and> \<not> afflicted saint) \<and> (recognizesMercy saint \<and> hasReasonForThanks saint) \<and> \<not> (\<forall>p. remembers p \<longrightarrow> afflicted p)"
proof -
 have earlier: "remembers saint \<and> \<not> afflicted saint" using remembered_misery_can_explain_praise_without_renewing_the_affliction[where saint=saint and celebratesMercy=praises and recallsMisery=remembers and blessed=blessed and afflicted=afflicted, OF praise object beatitude peace] .
 show ?thesis using earlier deliverance comparison gratitude by blast
qed

lemma gregorys_recovered_patient_remembers_pain_without_feeling_it_and_recognizes_a_debt_to_the_healer:
  fixes patient doctor :: "'person"
    and illness recovery :: "'occasion"
    and pain glad :: "'person \<Rightarrow> 'occasion \<Rightarrow> bool"
    and recalls :: "'person \<Rightarrow> 'occasion \<Rightarrow> 'occasion \<Rightarrow> bool"
    and curedBy knowsDebtTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes previous: "pain patient illness"
    and rejoices: "glad patient recovery"
    and memory: "recalls patient recovery illness"
    and health: "\<not> pain patient recovery"
    and healer: "curedBy patient doctor"
    and recognition: "\<forall>p h t u. curedBy p h \<longrightarrow> recalls p t u \<longrightarrow> pain p u \<longrightarrow> \<not> pain p t \<longrightarrow> knowsDebtTo p h"
  shows "(illness \<noteq> recovery \<and> knowsDebtTo patient doctor) \<and> \<not> (\<forall>p t u. recalls p t u \<longrightarrow> pain p u \<longrightarrow> pain p t)"
proof -
 have time: "(illness \<noteq> recovery \<and> recalls patient recovery illness \<and> glad patient recovery) \<and> \<not> (\<forall>p t u. recalls p t u \<longrightarrow> pain p u \<longrightarrow> pain p t)"
  using the_present_joy_of_one_who_remembers_sorrow_refutes_the_necessity_of_renewed_pain[where subject=patient and past=illness and now=recovery and sorrow=pain and joy=glad and recalls=recalls, OF previous rejoices memory health] .
 show ?thesis using time healer memory previous health recognition by blast
qed

lemma the_petitioner_and_the_angel_are_two_possible_learners_in_augustines_reading_of_being_made_known_before_god:
  fixes prayer :: "'petition"
    and petitioner angel :: "'person"
    and endurance ministry :: "'reading"
    and beforeGod :: "'reading \<Rightarrow> bool"
    and learns :: "'reading \<Rightarrow> 'person"
    and presented alreadyKnown firstInforms :: "'petition \<Rightarrow> bool"
  assumes first: "beforeGod endurance \<and> learns endurance = petitioner"
    and second: "beforeGod ministry \<and> learns ministry = angel"
    and persons: "petitioner \<noteq> angel"
    and offering: "presented prayer"
    and knowledge: "\<forall>p. alreadyKnown p"
    and newKnowledge: "\<forall>p. firstInforms p \<longrightarrow> \<not> alreadyKnown p"
  shows "(presented prayer \<and> \<not> firstInforms prayer) \<and> endurance \<noteq> ministry \<and> \<not> (\<forall>r. beforeGod r \<longrightarrow> learns r = angel) \<and> \<not> (\<forall>r. beforeGod r \<longrightarrow> learns r = petitioner)"
proof -
 note seen = presenting_a_petition_to_the_all_knowing_does_not_supply_previously_missing_information[where prayer=prayer and presented=presented and alreadyKnown=alreadyKnown and firstInforms=firstInforms, OF offering knowledge newKnowledge]
 have separate: "endurance \<noteq> ministry" using first second persons by metis
 show ?thesis using seen first second persons separate by metis
qed

lemma the_saints_knowledge_of_petitions_relevant_to_their_help_requires_no_decision_about_an_unrelated_event:
  fixes petition other :: "'event"
    and servesJoy servesAid :: "'event \<Rightarrow> bool"
  assumes request: "servesAid petition"
    and outside: "\<not> servesJoy other \<and> \<not> servesAid other"
  shows "(\<exists>narrow broad. (\<forall>e. servesJoy e \<or> servesAid e \<longrightarrow> narrow e \<and> broad e) \<and> narrow petition \<and> broad petition \<and> \<not> narrow other \<and> broad other) \<and> petition \<noteq> other"
proof -
 let ?narrow = "\<lambda>e. servesJoy e \<or> servesAid e"
 let ?broad = "\<lambda>e :: 'event. True"
 have agreed: "\<forall>e. servesJoy e \<or> servesAid e \<longrightarrow> ?narrow e \<and> ?broad e" by simp
 have diff: "petition \<noteq> other" using request outside by blast
 have models: "\<exists>narrow broad. (\<forall>e. servesJoy e \<or> servesAid e \<longrightarrow> narrow e \<and> broad e) \<and> narrow petition \<and> broad petition \<and> \<not> narrow other \<and> broad other"
  apply (rule exI[where x="?narrow"])
  apply (rule exI[where x="?broad"])
  using request outside agreed by blast
 show ?thesis using models diff by blast
qed

lemma referring_a_temporal_need_to_unchanging_truth_can_instruct_the_petitioner_in_the_good_on_which_its_own_beatitude_depends:
  fixes creature god :: "'being"
    and prayer :: "'petition"
    and mutable stable :: "'being \<Rightarrow> bool"
    and findsHappinessIn :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and offered known firstInforms :: "'petition \<Rightarrow> bool"
  assumes changeable: "mutable creature"
    and source: "stable god"
    and excludes: "\<forall>x. stable x \<longrightarrow> \<not> mutable x"
    and participation: "findsHappinessIn creature god"
    and petition: "offered prayer"
    and wisdom: "\<forall>p. known p"
    and novelty: "\<forall>p. firstInforms p \<longrightarrow> \<not> known p"
  shows "(offered prayer \<and> \<not> firstInforms prayer) \<and> creature \<noteq> god \<and> (\<exists>good. findsHappinessIn creature good \<and> stable good \<and> good \<noteq> creature) \<and> \<not> (\<forall>x y. findsHappinessIn x y \<longrightarrow> x = y)"
proof -
 note reported = presenting_a_petition_to_the_all_knowing_does_not_supply_previously_missing_information[where prayer=prayer and presented=offered and alreadyKnown=known and firstInforms=firstInforms, OF petition wisdom novelty]
 have diff: "creature \<noteq> god" using changeable source excludes by blast
 show ?thesis using reported diff source participation by metis
qed

end
