theory Lombard_Grace_Virtue_And_Exercise_Arguments
  imports Lombard_Consent_And_Free_Judgment_Arguments
begin

lemma willing_belief_does_not_make_the_unhealed_will_its_sufficient_cause:
  fixes preparation :: "'stage"
    and willing faith :: "'stage \<Rightarrow> bool"
  assumes consent: "\<forall>s. faith s \<longrightarrow> willing s"
    and seeks: "willing preparation"
    and awaits: "\<not> faith preparation"
  shows "(\<forall>s. faith s \<longrightarrow> willing s) \<and> \<not> (\<forall>s. willing s \<longrightarrow> faith s)"
  using assms by metis

lemma desiring_to_desire_the_good_differs_from_already_delighting_in_it:
  fixes seeker :: "'person"
    and sees wishesToDelight delights justified :: "'person \<Rightarrow> bool"
  assumes understands: "sees seeker"
    and wish: "wishesToDelight seeker"
    and weak: "\<not> delights seeker"
    and effective: "\<forall>p. justified p \<longrightarrow> delights p"
  shows "(sees seeker \<and> wishesToDelight seeker) \<and> \<not> justified seeker"
  using assms by metis

lemma one_gift_may_have_distinct_preparatory_and_cooperative_effects:
  fixes gift :: "'gift"
    and early later :: "'state"
    and prepares assists :: "'gift \<Rightarrow> 'state \<Rightarrow> bool"
    and acts :: "'state \<Rightarrow> bool"
  assumes preparesWill: "prepares gift early"
    and cooperates: "assists gift later"
    and waiting: "\<not> acts early"
    and performance: "acts later"
  shows "early \<noteq> later \<and> (\<exists>g. prepares g early \<and> assists g later)"
  using assms by metis

lemma the_middle_good_of_choice_cannot_be_identified_with_a_virtue_immune_to_misuse:
  fixes choice virtue :: "'good"
    and misusable necessaryForRight :: "'good \<Rightarrow> bool"
  assumes power: "necessaryForRight choice"
    and wrong: "misusable choice"
    and incorrupt: "\<not> misusable virtue"
  shows "necessaryForRight choice \<and> choice \<noteq> virtue"
  using assms by metis

lemma virtue_considered_as_the_principle_of_belief_is_distinct_from_its_exercise:
  fixes quality believing :: "'reality"
    and givenAlone actOfChoice :: "'reality \<Rightarrow> bool"
  assumes bestowed: "givenAlone quality"
    and unearned: "\<forall>x. givenAlone x \<longrightarrow> \<not> actOfChoice x"
    and exercise: "actOfChoice believing"
  shows "quality \<noteq> believing"
  using assms by metis

lemma grace_as_principal_source_and_the_wills_cooperation_do_not_compete_for_the_same_role:
  fixes believing :: "'act"
    and graced human merit :: "'act \<Rightarrow> bool"
  assumes gift: "graced believing"
    and exercise: "human believing"
    and reward: "\<forall>a. graced a \<longrightarrow> human a \<longrightarrow> merit a"
  shows "(\<exists>a. merit a \<and> graced a \<and> human a) \<and> \<not> (\<forall>a. graced a \<longrightarrow> \<not> human a)"
  using assms by metis

lemma an_interior_and_an_exterior_use_can_receive_different_classifications:
  fixes assent deed :: "'act"
    and inward outward virtue workOfVirtue :: "'act \<Rightarrow> bool"
  assumes will: "inward assent"
    and body: "outward deed"
    and innerRule: "\<forall>a. inward a \<longrightarrow> virtue a"
    and externalRule: "\<forall>a. outward a \<longrightarrow> workOfVirtue a \<and> \<not> virtue a"
  shows "virtue assent \<and> workOfVirtue deed \<and> assent \<noteq> deed"
  using assms by metis

lemma acts_good_for_temporal_life_need_not_be_meritorious_acts_of_charity:
  fixes cultivation :: "'act"
    and useful meritorious aided :: "'act \<Rightarrow> bool"
  assumes farming: "useful cultivation"
    and beforeAid: "\<not> aided cultivation"
    and meritRequires: "\<forall>x. meritorious x \<longrightarrow> aided x"
  shows "\<exists>x. useful x \<and> \<not> meritorious x"
  using assms by metis

lemma naming_an_act_for_the_virtue_that_produces_it_preserves_their_difference:
  fixes habit goodUse :: "'reality"
    and produces :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and calledVirtue :: "'reality \<Rightarrow> bool"
  assumes work: "produces habit goodUse"
    and priority: "\<forall>x. \<not> produces x x"
    and properName: "calledVirtue habit"
    and denomination: "\<forall>x y. calledVirtue x \<longrightarrow> produces x y \<longrightarrow> calledVirtue y"
  shows "calledVirtue habit \<and> calledVirtue goodUse \<and> habit \<noteq> goodUse"
  using assms by metis

lemma the_love_elicited_in_a_person_differs_from_its_uncreated_principle:
  fixes charity spirit loving :: "'reality"
    and changes :: "'reality \<Rightarrow> bool"
    and causes :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and elicitedByWill :: "'reality \<Rightarrow> bool"
  assumes teaching: "charity = spirit"
    and moves: "causes charity loving"
    and human: "elicitedByWill loving"
    and temporal: "\<forall>x. elicitedByWill x \<longrightarrow> changes x"
    and divine: "\<not> changes spirit"
  shows "causes spirit loving \<and> spirit \<noteq> loving \<and> elicitedByWill loving"
  using teaching moves human temporal divine causing_an_act_does_not_make_the_cause_the_mutable_act[of causes spirit loving changes] by metis

lemma a_quality_of_assent_can_remain_where_the_merit_of_life_is_absent:
  fixes believer :: "'person"
    and assent :: "'act"
    and elicits :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and believes hasCharity :: "'person \<Rightarrow> bool"
    and meritsLife :: "'act \<Rightarrow> bool"
  assumes faith: "believes believer"
    and exercise: "elicits believer assent"
    and unformed: "\<not> hasCharity believer"
    and condition: "\<forall>p a. elicits p a \<longrightarrow> meritsLife a \<longrightarrow> hasCharity p"
  shows "believes believer \<and> \<not> meritsLife assent \<and> \<not> (\<forall>p a. believes p \<longrightarrow> elicits p a \<longrightarrow> meritsLife a)"
  using assms by metis

lemma prevenient_mercy_reverses_the_proposed_causal_order_without_excluding_the_human_act_of_willing:
  fixes mercy willing :: "'process"
    and causes :: "'process \<Rightarrow> 'process \<Rightarrow> bool"
    and occurs :: "'process \<Rightarrow> bool"
  assumes priority: "causes mercy willing"
    and effective: "\<forall>a b. occurs a \<longrightarrow> causes a b \<longrightarrow> occurs b"
    and given: "occurs mercy"
    and asymmetry: "\<forall>a b. causes a b \<longrightarrow> \<not> causes b a"
  shows "occurs willing \<and> \<not> causes willing mercy"
  using assms by metis

lemma every_good_use_of_free_choice_classified_as_virtue_receives_its_goodness_from_god:
  fixes choice useOfChoice :: "'good"
    and middle great smallest virtue fromGod :: "'good \<Rightarrow> bool"
  assumes faculty: "middle choice"
    and useIsVirtue: "virtue useOfChoice"
    and rank: "\<forall>x. virtue x \<longrightarrow> great x"
    and donor: "\<forall>x. (great x \<or> middle x \<or> smallest x) \<longrightarrow> fromGod x"
  shows "fromGod choice \<and> great useOfChoice \<and> fromGod useOfChoice"
  using assms by metis

lemma equating_good_use_both_with_virtue_and_with_its_distinct_work_produces_the_difficulty:
  fixes habit useOfChoice operation :: "'reality"
  assumes principleDistinct: "habit \<noteq> operation"
  shows "(useOfChoice = habit \<longrightarrow> useOfChoice \<noteq> operation) \<and> (useOfChoice = operation \<longrightarrow> useOfChoice \<noteq> habit)"
  using assms by metis

lemma pauls_work_with_grace_excludes_both_his_inactivity_and_his_unaided_sufficiency:
  fixes paul :: "'agent"
    and works aided sufficientAlone :: "'agent \<Rightarrow> bool"
  assumes activity: "works paul"
    and condition: "\<forall>a. works a \<longrightarrow> aided a"
    and indispensable: "\<forall>a. works a \<longrightarrow> \<not> sufficientAlone a"
  shows "(works paul \<and> aided paul \<and> \<not> sufficientAlone paul) \<and> \<not> (\<forall>a. aided a \<longrightarrow> \<not> works a)"
  using assms by metis

lemma the_two_sorts_of_good_preceding_justification_do_not_supply_a_claim_to_first_grace_or_to_eternal_life:
  fixes disposition cultivation :: "'act"
    and prior aided earnsLife earnsFirstGrace :: "'act \<Rightarrow> bool"
    and firstGraceOwed :: "bool"
  assumes preparation: "prior disposition \<and> aided disposition"
    and ordinary: "prior cultivation \<and> \<not> aided cultivation"
    and undeserved: "\<not> firstGraceOwed"
    and desert: "\<forall>x. earnsFirstGrace x \<longrightarrow> firstGraceOwed"
    and life: "\<forall>x. prior x \<longrightarrow> \<not> earnsLife x"
  shows "(aided disposition \<and> \<not> earnsFirstGrace disposition \<and> \<not> earnsLife disposition) \<and> (\<not> aided cultivation \<and> \<not> earnsFirstGrace cultivation \<and> \<not> earnsLife cultivation) \<and> disposition \<noteq> cultivation"
  using assms by metis

lemma acting_before_cooperating_grace_leaves_room_for_divine_government_of_the_very_good_one_can_freely_choose:
  fixes cultivation :: "'act"
    and temporal meritorious cooperating governed :: "'act \<Rightarrow> bool"
  assumes farm: "temporal cultivation"
    and ordinary: "\<not> cooperating cultivation"
    and meritRequires: "\<forall>x. meritorious x \<longrightarrow> cooperating x"
    and providence: "\<forall>x. temporal x \<longrightarrow> governed x"
  shows "(\<exists>x. temporal x \<and> \<not> meritorious x) \<and> (\<exists>x. temporal x \<and> governed x \<and> \<not> cooperating x) \<and> \<not> (\<forall>x. \<not> cooperating x \<longrightarrow> \<not> governed x)"
proof -
 note limited = acts_good_for_temporal_life_need_not_be_meritorious_acts_of_charity[where cultivation=cultivation and useful=temporal and meritorious=meritorious and aided=cooperating, OF farm ordinary meritRequires]
 show ?thesis using limited farm ordinary providence by blast
qed

lemma an_ability_to_choose_a_temporal_good_does_not_supply_the_ability_to_begin_or_finish_every_work_directed_to_god:
  fixes house reconciliation :: "'work"
    and naturallyWilled directedToGod :: "'work \<Rightarrow> bool"
    and begunWithoutHelp finishedWithoutHelp :: "'work \<Rightarrow> bool"
  assumes household: "naturallyWilled house"
    and spiritual: "directedToGod reconciliation"
    and limit: "\<forall>w. directedToGod w \<longrightarrow> \<not> begunWithoutHelp w \<and> \<not> finishedWithoutHelp w"
  shows "(\<exists>w. naturallyWilled w) \<and> (\<exists>w. directedToGod w \<and> \<not> begunWithoutHelp w \<and> \<not> finishedWithoutHelp w) \<and> \<not> (\<forall>w. begunWithoutHelp w) \<and> \<not> (\<forall>w. finishedWithoutHelp w)"
  using assms by metis

lemma retaining_a_good_already_held_and_refusing_to_admit_an_evil_are_different_aims_within_the_two_transmitted_definitions_of_will:
  fixes good evil sought :: "'object"
    and alreadyHeld seeksRetention refusesAdmission seeksAcquisition :: "'object \<Rightarrow> bool"
  assumes kept: "seeksRetention good"
    and refused: "refusesAdmission evil"
    and outside: "\<not> alreadyHeld evil"
    and keeping: "\<forall>x. seeksRetention x \<longrightarrow> alreadyHeld x"
    and acquired: "seeksAcquisition sought"
  shows "(seeksAcquisition sought \<and> alreadyHeld good) \<and> (refusesAdmission evil \<and> \<not> seeksRetention evil) \<and> \<not> (\<forall>x. refusesAdmission x \<longrightarrow> seeksRetention x)"
  using assms by metis

lemma the_symmetry_of_two_required_conditions_does_not_explain_pauls_asymmetry_between_mercy_and_the_will:
  fixes mercy willing :: "'process"
    and causes :: "'process \<Rightarrow> 'process \<Rightarrow> bool"
    and occurs :: "'process \<Rightarrow> bool"
    and finishes :: "bool"
  assumes needed: "finishes \<longrightarrow> occurs willing \<and> occurs mercy"
    and prepares: "causes mercy willing"
    and effective: "\<forall>x y. occurs x \<longrightarrow> causes x y \<longrightarrow> occurs y"
    and given: "occurs mercy"
    and asymmetry: "\<forall>x y. causes x y \<longrightarrow> \<not> causes y x"
  shows "((finishes \<longrightarrow> occurs willing \<and> occurs mercy) \<longleftrightarrow> (finishes \<longrightarrow> occurs mercy \<and> occurs willing)) \<and> (occurs willing \<and> \<not> causes willing mercy) \<and> (finishes \<longrightarrow> occurs mercy)"
proof -
 note actual = prevenient_mercy_reverses_the_proposed_causal_order_without_excluding_the_human_act_of_willing[where mercy=mercy and willing=willing and causes=causes and occurs=occurs, OF prepares effective given asymmetry]
 show ?thesis using actual needed by blast
qed

lemma faith_received_as_a_gift_can_be_the_means_of_justification_without_giving_the_recipient_an_unaided_first_claim:
  fixes faith justification :: "'gift"
    and received possessed firstIndependent :: "'gift \<Rightarrow> bool"
    and secures :: "'gift \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes believes: "possessed faith"
    and measure: "\<forall>x. possessed x \<longrightarrow> received x"
    and throughFaith: "secures faith justification"
    and own: "\<forall>x. firstIndependent x \<longrightarrow> \<not> received x"
  shows "(\<exists>g. received g \<and> secures g justification) \<and> \<not> firstIndependent faith \<and> \<not> (\<forall>g. secures g justification \<longrightarrow> firstIndependent g)"
  using assms by metis

lemma the_gratuitous_liberation_of_a_will_that_can_sin_and_live_rightly_must_precede_the_merit_of_its_good_willing:
  fixes fault good :: "'act"
    and usesWill rightLiving liberated assisted :: "'act \<Rightarrow> bool"
    and precedesMerit paidForPriorMerit gratuitous :: "bool"
  assumes sin: "usesWill fault \<and> \<not> rightLiving fault"
    and upright: "rightLiving good"
    and byWill: "\<forall>x. rightLiving x \<longrightarrow> usesWill x"
    and requiresHealing: "\<forall>x. rightLiving x \<longrightarrow> liberated x \<and> assisted x"
    and alternative: "\<not> precedesMerit \<longrightarrow> paidForPriorMerit"
    and gift: "gratuitous"
    and debt: "paidForPriorMerit \<longrightarrow> \<not> gratuitous"
  shows "(usesWill fault \<and> usesWill good \<and> \<not> (\<forall>x. usesWill x \<longrightarrow> rightLiving x)) \<and> (liberated good \<and> assisted good) \<and> precedesMerit"
  using assms by metis

lemma on_the_reported_one_gift_account_the_operating_and_cooperating_names_follow_distinct_effects_of_the_same_virtue:
  fixes gift :: "'gift"
    and early later :: "'stage"
    and prepares assists :: "'gift \<Rightarrow> 'stage \<Rightarrow> bool"
    and acts :: "'stage \<Rightarrow> bool"
    and grace virtue operating cooperating :: "'gift \<Rightarrow> bool"
  assumes reported: "grace gift \<and> virtue gift \<and> prepares gift early \<and> assists gift later"
    and pending: "\<not> acts early"
    and performed: "acts later"
    and preparatoryName: "\<forall>g. prepares g early \<longrightarrow> operating g"
    and assistingName: "\<forall>g. assists g later \<longrightarrow> cooperating g"
  shows "((operating gift \<and> cooperating gift) \<and> (grace gift \<and> virtue gift)) \<and> (early \<noteq> later \<and> (\<exists>g. prepares g early \<and> assists g later)) \<and> \<not> (\<forall>g h. operating g \<longrightarrow> cooperating h \<longrightarrow> g \<noteq> h)"
proof -
 have first: "prepares gift early" and second: "assists gift later" using reported by blast+
 note stages = one_gift_may_have_distinct_preparatory_and_cooperative_effects[where gift=gift and early=early and later=later and prepares=prepares and assists=assists and acts=acts, OF first second pending performed]
 show ?thesis using reported stages preparatoryName assistingName by blast
qed

lemma the_two_schools_can_name_the_inward_good_use_a_virtue_while_disagreeing_whether_it_is_the_virtue_that_produces_it:
  fixes gift inward :: "'reality"
    and produces :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and namedOnQualityView properOnQualityView properOnActView :: "'reality \<Rightarrow> bool"
  assumes work: "produces gift inward"
    and priority: "\<forall>x. \<not> produces x x"
    and qualityName: "namedOnQualityView gift"
    and denomination: "\<forall>x y. namedOnQualityView x \<longrightarrow> produces x y \<longrightarrow> namedOnQualityView y"
    and principal: "properOnQualityView inward \<longrightarrow> inward = gift"
    and interior: "properOnActView inward"
  shows "(namedOnQualityView inward \<and> properOnActView inward \<and> \<not> properOnQualityView inward) \<and> (gift \<noteq> inward \<and> \<not> (\<forall>x. properOnActView x \<longleftrightarrow> properOnQualityView x))"
proof -
 note names = naming_an_act_for_the_virtue_that_produces_it_preserves_their_difference[where habit=gift and goodUse=inward and produces=produces and calledVirtue=namedOnQualityView, OF work priority qualityName denomination]
 show ?thesis using names principal interior by blast
qed

end
