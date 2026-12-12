theory Lombard_Human_Intention_Arguments
  imports Lombard_Signs_And_Permission_Arguments
begin

lemma disobedience_can_be_permitted_without_being_an_act_of_divine_authorship:
  fixes violation :: "'action"
    and occurs positiveWill prevents authors permits forbidden :: "'action \<Rightarrow> bool"
  assumes actual: "occurs violation"
    and notAuthor: "\<not> authors violation"
    and creation: "\<forall>x. positiveWill x \<longrightarrow> authors x"
    and prevention: "\<forall>x. prevents x \<longrightarrow> \<not> occurs x"
    and permission: "permits violation"
    and prohibition: "forbidden violation"
  shows "(forbidden violation \<and> permits violation) \<and> \<not> positiveWill violation \<and> \<not> prevents violation"
proof -
  have earlier: "permits violation \<and> \<not> positiveWill violation \<and> \<not> prevents violation"
    by (rule a_will_to_permit_an_event_need_not_be_a_will_to_cause_it[where evil=violation and occurs=occurs and positiveWill=positiveWill and prevents=prevents and authors=authors and permits=permits, OF actual notAuthor creation prevention permission])
  show ?thesis using earlier prohibition by blast
qed

lemma a_command_can_make_justice_known_without_decreeing_its_completion:
  fixes immolation :: "'action"
    and commands decrees occurs teaches :: "'action \<Rightarrow> bool"
  assumes command: "commands immolation"
    and spared: "\<not> occurs immolation"
    and efficacy: "\<forall>a. decrees a \<longrightarrow> occurs a"
    and instruction: "\<forall>a. commands a \<longrightarrow> teaches a"
  shows "teaches immolation \<and> \<not> (\<forall>a. commands a \<longrightarrow> decrees a)"
proof (rule conjI)
  show "teaches immolation" using command instruction by blast
  show "\<not> (\<forall>a. commands a \<longrightarrow> decrees a)"
    by (rule conjunct2[OF command_to_abraham_is_not_a_decree_of_completion[where immolation=immolation and commands=commands and decrees=decrees and occurs=occurs, OF command spared efficacy]])
qed

lemma a_fitting_object_without_a_right_end_does_not_suffice_for_good_will:
  fixes choice :: "'intention"
    and fitting rightEnd good :: "'intention \<Rightarrow> bool"
  assumes object: "fitting choice"
    and distorted: "\<not> rightEnd choice"
    and norm: "\<forall>i. good i \<longrightarrow> rightEnd i"
  shows "fitting choice \<and> \<not> good choice"
  using assms by metis

lemma willing_the_redemptive_passion_does_not_include_willing_the_culpable_act:
  fixes passion fault :: "'action"
    and occurs positiveWill prevents authors permits :: "'action \<Rightarrow> bool"
  assumes redemption: "positiveWill passion"
    and actual: "occurs fault"
    and notAuthor: "\<not> authors fault"
    and creation: "\<forall>a. positiveWill a \<longrightarrow> authors a"
    and prevention: "\<forall>a. prevents a \<longrightarrow> \<not> occurs a"
    and permission: "permits fault"
  shows "positiveWill passion \<and> \<not> positiveWill fault \<and> passion \<noteq> fault"
proof -
  have permitted: "permits fault \<and> \<not> positiveWill fault \<and> \<not> prevents fault"
    by (rule a_will_to_permit_an_event_need_not_be_a_will_to_cause_it[where evil=fault and occurs=occurs and positiveWill=positiveWill and prevents=prevents and authors=authors and permits=permits, OF actual notAuthor creation prevention permission])
  show ?thesis using permitted redemption by blast
qed

lemma a_martyrs_suffering_can_benefit_others_without_redeeming_them:
  fixes paul christ :: "'suffering"
    and benefits redeems :: "'suffering \<Rightarrow> bool"
  assumes profit: "benefits paul"
    and distinct: "paul \<noteq> christ"
    and unique: "\<forall>s. redeems s \<longrightarrow> s = christ"
  shows "benefits paul \<and> \<not> redeems paul"
  using assms by metis

lemma pardon_of_the_penitent_and_judgment_of_the_persistent_are_alternative_fulfilments_concerning_the_sinner:
  fixes penitent persistent :: "'person"
    and sinned repents persists pardoned judged fulfilled :: "'person \<Rightarrow> bool"
  assumes first: "sinned penitent \<and> repents penitent"
    and second: "sinned persistent \<and> persists persistent"
    and mercy: "\<forall>p. sinned p \<longrightarrow> repents p \<longrightarrow> pardoned p"
    and justice: "\<forall>p. sinned p \<longrightarrow> persists p \<longrightarrow> judged p"
    and accomplishment: "\<forall>p. pardoned p \<or> judged p \<longrightarrow> fulfilled p"
  shows "(pardoned penitent \<and> fulfilled penitent) \<and> (judged persistent \<and> fulfilled persistent)"
  using assms by metis

lemma two_pious_wills_can_seek_opposed_outcomes_for_paul_on_account_of_different_right_ends:
  fixes reward compassion :: "'intention"
    and wantsSuffering hasRightEnd good :: "'intention \<Rightarrow> bool"
  assumes rewardEnd: "hasRightEnd reward"
    and rescueEnd: "hasRightEnd compassion"
    and assent: "wantsSuffering reward"
    and dissent: "\<not> wantsSuffering compassion"
    and assessment: "\<forall>i. hasRightEnd i \<longrightarrow> good i"
  shows "(good reward \<and> good compassion) \<and> (wantsSuffering reward \<and> \<not> wantsSuffering compassion) \<and> \<not> (\<forall>i j. good i \<longrightarrow> good j \<longrightarrow> (wantsSuffering i \<longleftrightarrow> wantsSuffering j))"
  using assms by metis

lemma fulfilling_a_command_by_obedience_differs_from_being_the_subject_of_its_pardon_or_judgment:
  fixes obedient penitent persistent :: "'person"
    and sinned repents persists pardoned judged fulfilled obeys byAgent :: "'person \<Rightarrow> bool"
  assumes first: "sinned penitent \<and> repents penitent"
    and second: "sinned persistent \<and> persists persistent"
    and mercy: "\<forall>p. sinned p \<longrightarrow> repents p \<longrightarrow> pardoned p"
    and justice: "\<forall>p. sinned p \<longrightarrow> persists p \<longrightarrow> judged p"
    and plan: "\<forall>p. pardoned p \<or> judged p \<longrightarrow> fulfilled p"
    and service: "obeys obedient"
    and agency: "\<forall>p. byAgent p \<longleftrightarrow> obeys p"
    and refusal: "\<not> obeys persistent"
  shows "(byAgent obedient \<and> pardoned penitent \<and> fulfilled penitent) \<and> (judged persistent \<and> fulfilled persistent \<and> \<not> byAgent persistent) \<and> \<not> (\<forall>p. fulfilled p \<longrightarrow> byAgent p)"
proof -
  note p = pardon_of_the_penitent_and_judgment_of_the_persistent_are_alternative_fulfilments_concerning_the_sinner[where penitent=penitent and persistent=persistent and sinned=sinned and repents=repents and persists=persists and pardoned=pardoned and judged=judged and fulfilled=fulfilled, OF first second mercy justice plan]
  show ?thesis using p agency refusal service by blast
qed

lemma the_good_use_of_a_creatures_act_and_its_opposition_to_a_precept_can_hold_under_one_permission:
  fixes violation :: "'act"
    and outcome :: "'fruit"
    and occurs willed prevents authors permits forbidden :: "'act \<Rightarrow> bool"
    and serves :: "'act \<Rightarrow> 'fruit \<Rightarrow> bool"
    and good :: "'fruit \<Rightarrow> bool"
  assumes actual: "occurs violation"
    and noAuthor: "\<not> authors violation"
    and positive: "\<forall>x. willed x \<longrightarrow> authors x"
    and negative: "\<forall>x. prevents x \<longrightarrow> \<not> occurs x"
    and leave: "permits violation"
    and precept: "forbidden violation"
    and useOf: "serves violation outcome"
    and fruit: "good outcome"
  shows "((forbidden violation \<and> permits violation) \<and> \<not> willed violation \<and> \<not> prevents violation) \<and> (\<exists>y. serves violation y \<and> good y)"
proof -
  note p = disobedience_can_be_permitted_without_being_an_act_of_divine_authorship[where violation=violation and occurs=occurs and positiveWill=willed and prevents=prevents and authors=authors and permits=permits and forbidden=forbidden, OF actual noAuthor positive negative leave precept]
  show ?thesis using p useOf fruit by blast
qed

lemma the_psalms_works_of_men_can_be_outside_positive_approval_and_still_fall_within_voluntary_permission:
  fixes fault :: "'act"
    and permission pleasure :: "'reality"
    and human permitted approved :: "'act \<Rightarrow> bool"
    and eternal :: "'reality \<Rightarrow> bool"
    and signifies :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes work: "human fault"
    and leave: "permitted fault"
    and defect: "\<not> approved fault"
    and reference: "signifies permission pleasure"
    and temporal: "\<not> eternal permission"
    and lasting: "eternal pleasure"
  shows "(human fault \<and> permitted fault \<and> \<not> approved fault) \<and> (signifies permission pleasure \<and> permission \<noteq> pleasure) \<and> \<not> (\<forall>x. \<not> approved x \<longrightarrow> \<not> permitted x)"
proof -
  note p = a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct[where sign=permission and goodPleasure=pleasure and eternal=eternal and signifies=signifies, OF reference temporal lasting]
  show ?thesis using p work leave defect by blast
qed

lemma the_brothers_sale_of_joseph_furthers_the_very_outcome_they_sought_to_avoid:
  fixes sale inEgypt advancement grain famine approach homage :: "'event"
    and happens intendedAvoid intendedProduce :: "'event \<Rightarrow> bool"
  assumes deed: "happens sale"
    and transport: "happens sale \<longrightarrow> happens inEgypt"
    and rise: "happens inEgypt \<longrightarrow> happens advancement"
    and office: "happens advancement \<longrightarrow> happens grain"
    and scarcity: "happens famine"
    and visit: "happens grain \<longrightarrow> happens famine \<longrightarrow> happens approach"
    and bow: "happens approach \<longrightarrow> happens homage"
    and plan: "intendedAvoid homage"
    and opposed: "\<forall>e. intendedAvoid e \<longrightarrow> \<not> intendedProduce e"
  shows "(happens inEgypt \<and> happens grain \<and> happens homage) \<and> (intendedAvoid homage \<and> \<not> intendedProduce homage) \<and> \<not> (\<forall>e. intendedAvoid e \<longrightarrow> \<not> happens e)"
using assms by blast

lemma the_fact_that_a_scheme_furthers_an_opposed_end_neither_makes_its_agent_obedient_nor_means_every_scheme_succeeds:
  fixes used thwarted :: "'scheme"
    and wrong endsDone servesOrder guilty :: "'scheme \<Rightarrow> bool"
  assumes intents: "wrong used \<and> wrong thwarted"
    and completed: "endsDone used"
    and restrained: "\<not> endsDone thwarted"
    and service: "servesOrder used"
    and blame: "\<forall>s. wrong s \<longrightarrow> guilty s"
  shows "(servesOrder used \<and> endsDone used \<and> guilty used) \<and> (\<not> endsDone thwarted \<and> guilty thwarted) \<and> \<not> (\<forall>s. wrong s \<longrightarrow> endsDone s)"
using assms by blast

lemma the_punishment_which_is_an_evil_for_the_recipient_can_be_just_without_making_the_judge_morally_evil:
  fixes penalty :: "'sentence"
    and sufferedEvil due just badJudgment :: "'sentence \<Rightarrow> bool"
  assumes hardship: "sufferedEvil penalty"
    and desert: "due penalty"
    and equity: "\<forall>s. due s \<longrightarrow> just s"
    and quality: "\<forall>s. just s \<longrightarrow> \<not> badJudgment s"
  shows "(sufferedEvil penalty \<and> just penalty \<and> \<not> badJudgment penalty) \<and> \<not> (\<forall>s. sufferedEvil s \<longrightarrow> badJudgment s)"
using assms by blast

lemma a_universal_command_can_reveal_justice_to_all_while_only_some_adhere_to_what_it_prescribes:
  fixes faithful resistant :: "'person"
    and commanded obeys knows excusedByIgnorance rewarded judged intended :: "'person \<Rightarrow> bool"
  assumes universality: "\<forall>p. commanded p"
    and instruction: "\<forall>p. commanded p \<longrightarrow> knows p"
    and awareness: "\<forall>p. knows p \<longrightarrow> \<not> excusedByIgnorance p"
    and responses: "obeys faithful \<and> \<not> obeys resistant"
    and award: "\<forall>p. obeys p \<longrightarrow> rewarded p"
    and penalty: "\<forall>p. commanded p \<longrightarrow> \<not> obeys p \<longrightarrow> judged p"
    and efficacy: "\<forall>p. intended p \<longrightarrow> obeys p"
  shows "(rewarded faithful \<and> judged resistant \<and> \<not> excusedByIgnorance resistant) \<and> \<not> (\<forall>p. commanded p \<longrightarrow> intended p)"
using assms by blast

lemma a_good_thing_can_be_unfitting_for_this_agent_and_a_fitting_thing_can_be_willed_to_a_wrong_end:
  fixes unsuitable misdirected :: "'intention"
    and valuable fitting rightEnd upright :: "'intention \<Rightarrow> bool"
  assumes objects: "valuable unsuitable \<and> valuable misdirected"
    and roles: "\<not> fitting unsuitable \<and> fitting misdirected"
    and wrong: "\<not> rightEnd misdirected"
    and office: "\<forall>i. upright i \<longrightarrow> fitting i"
    and purpose: "\<forall>i. upright i \<longrightarrow> rightEnd i"
  shows "(valuable unsuitable \<and> \<not> upright unsuitable) \<and> (valuable misdirected \<and> fitting misdirected \<and> \<not> upright misdirected) \<and> unsuitable \<noteq> misdirected"
proof -
  note second = a_fitting_object_without_a_right_end_does_not_suffice_for_good_will[where choice=misdirected and fitting=fitting and rightEnd=rightEnd and good=upright, OF roles[THEN conjunct2] wrong purpose]
  show ?thesis using second objects roles office by blast
qed

lemma the_approval_expressed_by_knowing_my_sitting_depends_on_the_sense_and_speaker_of_the_psalm:
  fixes sitting passion fault :: "'act"
    and judged known approved :: "'act \<Rightarrow> bool"
  assumes voice: "sitting = passion"
    and reading: "approved sitting"
    and verdict: "judged fault"
    and justice: "\<forall>x. judged x \<longrightarrow> known x"
    and culpability: "\<not> approved fault"
  shows "(approved passion \<and> known fault) \<and> passion \<noteq> fault \<and> \<not> (\<forall>x. known x \<longrightarrow> approved x)"
proof -
  note limit = judgment_of_an_unapproved_fault_requires_knowledge_of_it[where fault=fault and judged=judged and known=known and approved=approved, OF verdict justice culpability]
  show ?thesis using limit voice reading culpability by blast
qed

lemma identifying_the_assailants_in_the_description_of_the_suffering_does_not_transfer_approval_to_their_choice:
  fixes patient fault :: "'aspect"
    and episode :: "'aspect \<Rightarrow> 'episode"
    and occurs willed prevents authors permits :: "'aspect \<Rightarrow> bool"
  assumes same: "episode patient = episode fault"
    and redemption: "willed patient"
    and deed: "occurs fault"
    and innocence: "\<not> authors fault"
    and authorship: "\<forall>x. willed x \<longrightarrow> authors x"
    and efficacy: "\<forall>x. prevents x \<longrightarrow> \<not> occurs x"
    and permission: "permits fault"
  shows "(willed patient \<and> \<not> willed fault \<and> \<not> prevents fault) \<and> \<not> (\<forall>x y. episode x = episode y \<longrightarrow> willed x \<longrightarrow> willed y)"
proof -
  note p = willing_the_redemptive_passion_does_not_include_willing_the_culpable_act[where passion=patient and fault=fault and occurs=occurs and positiveWill=willed and prevents=prevents and authors=authors and permits=permits, OF redemption deed innocence authorship efficacy permission]
  show ?thesis using p same efficacy deed by blast
qed

lemma the_rebuke_of_peter_bears_on_his_refusal_of_the_announced_redemptive_suffering:
  fixes peter :: "'person"
    and passion :: "'course"
    and confesses :: "'person \<Rightarrow> bool"
    and saving :: "'course \<Rightarrow> bool"
    and refuses assents reprovedFor :: "'person \<Rightarrow> 'course \<Rightarrow> bool"
  assumes profession: "confesses peter"
    and resistance: "refuses peter passion"
    and redemption: "saving passion"
    and contrary: "\<forall>p c. refuses p c \<longrightarrow> \<not> assents p c"
    and rebuke: "\<forall>p c. saving c \<longrightarrow> refuses p c \<longrightarrow> reprovedFor p c"
  shows "(confesses peter \<and> reprovedFor peter passion) \<and> \<not> (\<forall>p c. confesses p \<longrightarrow> saving c \<longrightarrow> assents p c)"
using assms by blast

lemma the_same_passion_can_be_an_occasion_for_joy_in_deliverance_and_sorrow_at_the_torment:
  fixes passion :: "'event"
    and rescue suffering :: "'ground"
    and liberates torments joys grieves :: "'event \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes fruit: "liberates passion rescue"
    and pain: "torments passion suffering"
    and glad: "\<forall>x r. liberates x r \<longrightarrow> joys x r"
    and compassion: "\<forall>x r. torments x r \<longrightarrow> grieves x r \<and> \<not> joys x r"
  shows "(joys passion rescue \<and> grieves passion suffering) \<and> \<not> joys passion suffering \<and> rescue \<noteq> suffering"
using assms by blast

lemma the_fruitfulness_of_a_martyrs_example_and_the_payment_of_anothers_debt_have_different_conditions:
  fixes martyr christ :: "'suffering"
    and exampleOfPatience benefits redeems paysAnother :: "'suffering \<Rightarrow> bool"
  assumes witness: "exampleOfPatience martyr"
    and profit: "\<forall>x. exampleOfPatience x \<longrightarrow> benefits x"
    and member: "martyr \<noteq> christ"
    and uniqueness: "\<forall>x. redeems x \<longrightarrow> x = christ"
    and payment: "\<forall>x. paysAnother x \<longrightarrow> redeems x"
  shows "(exampleOfPatience martyr \<and> benefits martyr \<and> \<not> paysAnother martyr) \<and> \<not> (\<forall>x. benefits x \<longrightarrow> redeems x)"
proof -
  have benefit: "benefits martyr" using profit witness by blast
  note m = a_martyrs_suffering_can_benefit_others_without_redeeming_them[where paul=martyr and christ=christ and benefits=benefits and redeems=redeems, OF benefit member uniqueness]
  show ?thesis using m witness payment by blast
qed

lemma a_warning_that_paul_will_be_bound_and_a_request_that_he_avoid_the_city_have_distinct_speakers_and_force:
  fixes prophecy plea :: "'speech"
    and agabus companions :: "'person"
    and speaker :: "'speech \<Rightarrow> 'person"
    and predicts asksToStay :: "'speech \<Rightarrow> bool"
    and cares wantsBinding upright :: "'person \<Rightarrow> bool"
  assumes voices: "speaker prophecy = agabus \<and> speaker plea = companions"
    and distinct: "agabus \<noteq> companions"
    and forecast: "predicts prophecy"
    and request: "asksToStay plea"
    and endOfPlea: "\<forall>s. asksToStay s \<longrightarrow> cares (speaker s) \<and> \<not> wantsBinding (speaker s)"
    and compassion: "\<forall>p. cares p \<longrightarrow> upright p"
  shows "(predicts prophecy \<and> asksToStay plea \<and> prophecy \<noteq> plea) \<and> (upright companions \<and> \<not> wantsBinding companions)"
using assms by blast

lemma sharing_the_outcome_of_christs_death_does_not_make_the_price_sought_by_judas_the_price_of_redemption:
  fixes betrayal :: "'act"
    and salvation price :: "'fruit"
    and occasions :: "'act \<Rightarrow> 'fruit \<Rightarrow> bool"
    and goodFruit intended procuredAsEnd :: "'fruit \<Rightarrow> bool"
    and goodInItself :: "'act \<Rightarrow> bool"
  assumes occasion: "occasions betrayal salvation"
    and benefit: "goodFruit salvation"
    and evil: "\<not> goodInItself betrayal"
    and aim: "\<not> intended salvation"
    and design: "\<forall>y. procuredAsEnd y \<longrightarrow> intended y"
    and payment: "intended price"
  shows "((\<exists>y. occasions betrayal y \<and> goodFruit y) \<and> \<not> goodInItself betrayal) \<and> (\<not> procuredAsEnd salvation \<and> price \<noteq> salvation)"
proof -
  note p = receiving_a_good_from_the_betrayal_does_not_make_the_betrayer_the_author_of_the_good_as_such[where betrayal=betrayal and salvation=salvation and occasions=occasions and goodFruit=goodFruit and intended=intended and procuredAsEnd=procuredAsEnd and goodInItself=goodInItself, OF occasion benefit evil aim design]
  show ?thesis using p aim payment by blast
qed

lemma the_friends_who_sought_to_spare_paul_can_belong_to_god_while_the_hostile_agents_fulfill_the_announced_event:
  fixes hopeful friends assailants :: "'person"
    and wantsSuffering rightEnd pious fulfills :: "'person \<Rightarrow> bool"
  assumes reward: "rightEnd hopeful"
    and sympathy: "rightEnd friends"
    and hope: "wantsSuffering hopeful"
    and concern: "\<not> wantsSuffering friends"
    and charity: "\<forall>p. rightEnd p \<longrightarrow> pious p"
    and history: "fulfills assailants \<and> \<not> fulfills friends"
    and hostility: "\<not> pious assailants"
  shows "(pious friends \<and> \<not> fulfills friends) \<and> (fulfills assailants \<and> \<not> pious assailants) \<and> \<not> (\<forall>p. pious p \<longleftrightarrow> fulfills p)"
proof -
  note alternatives = two_pious_wills_can_seek_opposed_outcomes_for_paul_on_account_of_different_right_ends[where reward=hopeful and compassion=friends and wantsSuffering=wantsSuffering and hasRightEnd=rightEnd and good=pious, OF reward sympathy hope concern charity]
  show ?thesis using alternatives history hostility by blast
qed

end
