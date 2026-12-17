theory Lombard_Perseverance_And_Divine_Love_Arguments
  imports Lombard_Ordered_Affection_And_Enemies_Arguments
begin

lemma being_good_for_a_time_does_not_entail_final_perseverance:
  fixes disciple :: "'person"
    and presentJust charityNow perseveres finalGood :: "'person \<Rightarrow> bool"
  assumes entry: "presentJust disciple"
    and current: "\<forall>p. presentJust p \<longrightarrow> charityNow p"
    and later: "\<not> finalGood disciple"
    and completion: "\<forall>p. perseveres p \<longrightarrow> finalGood p"
  shows "charityNow disciple \<and> \<not> (\<forall>p. charityNow p \<longrightarrow> perseveres p)"
  using assms by metis

lemma abiding_love_can_lose_its_imperfection_without_the_love_itself_ceasing:
  fixes way glory :: "'stage"
    and love imperfect :: "'stage \<Rightarrow> bool"
  assumes journey: "love way \<and> imperfect way"
    and arrival: "love glory \<and> \<not> imperfect glory"
  shows "(love way \<and> love glory) \<and> \<not> (\<forall>t. love t \<longrightarrow> imperfect t)"
  using assms by metis

lemma love_of_every_created_good_can_coexist_with_hatred_of_the_fault_committed:
  fixes person fault :: "'object"
    and created good loved hated :: "'object \<Rightarrow> bool"
  assumes creation: "created person"
    and works: "\<forall>x. created x \<longrightarrow> good x"
    and goodness: "\<forall>x. good x \<longrightarrow> loved x"
    and culpability: "hated fault"
    and opposed: "\<forall>x. hated x \<longrightarrow> \<not> loved x"
  shows "(\<forall>x. created x \<longrightarrow> loved x) \<and> (loved person \<and> hated fault) \<and> person \<noteq> fault"
  using assms by metis

lemma a_new_effect_of_love_does_not_require_a_new_intrinsic_act_of_loving:
  fixes before after :: "'time"
    and intrinsic :: "'time \<Rightarrow> 'act"
    and receives :: "'time \<Rightarrow> bool"
  assumes unchanged: "\<forall>t. intrinsic t = intrinsic before"
    and earlier: "\<not> receives before"
    and gift: "receives after"
  shows "(\<not> receives before \<and> receives after) \<and> intrinsic before = intrinsic after \<and> \<not> (\<forall>a b. intrinsic a = intrinsic b \<longrightarrow> (receives a \<longleftrightarrow> receives b))"
  using assms by metis

lemma the_spirits_continuing_assistance_does_not_require_continuous_miraculous_power:
  fixes ordinary :: "'time"
    and sustainsVirtue enablesSign :: "'time \<Rightarrow> bool"
  assumes abides: "\<forall>t. sustainsVirtue t"
    and intermittent: "\<not> enablesSign ordinary"
  shows "(\<exists>t. sustainsVirtue t \<and> \<not> enablesSign t) \<and> \<not> (\<forall>t. sustainsVirtue t \<longrightarrow> enablesSign t)"
  using assms by metis

lemma charity_according_to_the_heavenly_order_does_not_imply_an_unfulfilled_wish_to_save_everyone:
  fixes outside :: "'person"
    and willsSaved elect saved :: "'person \<Rightarrow> bool"
  assumes conformity: "\<forall>p. willsSaved p \<longrightarrow> elect p"
    and salvation: "\<forall>p. elect p \<longrightarrow> saved p"
    and other: "\<not> elect outside"
  shows "(\<forall>p. willsSaved p \<longrightarrow> saved p) \<and> \<not> (\<forall>p. willsSaved p)"
  using assms by metis

lemma the_argument_from_the_fountain_requires_excluding_the_finally_lost_from_it_at_every_time:
  fixes lost stranger :: "'person \<Rightarrow> bool"
    and shares :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes lastWord: "\<forall>p. lost p \<longrightarrow> stranger p"
    and exclusion: "\<forall>p. stranger p \<longrightarrow> (\<forall>t. \<not> shares p t)"
  shows "\<forall>p. (\<exists>t. shares p t) \<longrightarrow> \<not> lost p"
  using assms by metis

lemma once_possessed_charity_can_be_real_without_bringing_its_possessor_to_beatitude:
  fixes disciple :: "'person"
    and justNow hasCharity perseveres finallyGood broughtToBeatitude :: "'person \<Rightarrow> bool"
  assumes justice: "justNow disciple"
    and possession: "\<forall>p. justNow p \<longrightarrow> hasCharity p"
    and endState: "\<not> finallyGood disciple"
    and completion: "\<forall>p. perseveres p \<longrightarrow> finallyGood p"
    and endOfCharity: "\<forall>p. broughtToBeatitude p \<longrightarrow> finallyGood p"
  shows "(hasCharity disciple \<and> \<not> broughtToBeatitude disciple) \<and> \<not> (\<forall>p. hasCharity p \<longrightarrow> broughtToBeatitude p) \<and> \<not> (\<forall>p. hasCharity p \<longrightarrow> perseveres p)"
proof -
 have earlier: "hasCharity disciple \<and> \<not> (\<forall>p. hasCharity p \<longrightarrow> perseveres p)"
   by (rule being_good_for_a_time_does_not_entail_final_perseverance[where disciple=disciple and presentJust=justNow and charityNow=hasCharity and perseveres=perseveres and finalGood=finallyGood, OF justice possession endState completion])
 show ?thesis using earlier endOfCharity endState by blast
qed

lemma excluding_the_finally_lost_from_the_fountain_at_the_end_does_not_exclude_an_earlier_participation:
  fixes disciple :: "'person"
    and earlier last :: "'time"
    and lost stranger :: "'person \<Rightarrow> bool"
    and shares :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes past: "shares disciple earlier"
    and finalLoss: "lost disciple"
    and strangers: "\<forall>p. lost p \<longrightarrow> stranger p"
    and lastDay: "\<forall>p. stranger p \<longrightarrow> \<not> shares p last"
  shows "(shares disciple earlier \<and> \<not> shares disciple last) \<and> earlier \<noteq> last \<and> \<not> (\<forall>p. stranger p \<longrightarrow> (\<forall>t. \<not> shares p t))"
proof -
 have excluded: "\<not> shares disciple last" using lastDay strangers finalLoss by blast
 have different: "earlier \<noteq> last" using past excluded by auto
 have scope: "\<not> (\<forall>p. stranger p \<longrightarrow> (\<forall>t. \<not> shares p t))"
 proof
   assume all: "\<forall>p. stranger p \<longrightarrow> (\<forall>t. \<not> shares p t)"
   have argument: "\<forall>p. (\<exists>t. shares p t) \<longrightarrow> \<not> lost p"
     by (rule the_argument_from_the_fountain_requires_excluding_the_finally_lost_from_it_at_every_time[where lost=lost and stranger=stranger and shares=shares, OF strangers all])
   from argument past finalLoss show False by blast
 qed
 from past excluded different scope show ?thesis by blast
qed

lemma indefectibility_assigned_to_perfected_charity_does_not_extend_to_every_grade_of_love:
  fixes learner mature :: "'person"
    and earlier later :: "'time"
    and hasCharity perfected :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes beginning: "hasCharity learner earlier"
    and failure: "\<not> hasCharity learner later"
    and rooted: "perfected mature earlier"
    and retention: "\<forall>p. perfected p earlier \<longrightarrow> hasCharity p later"
  shows "(hasCharity mature later \<and> \<not> perfected learner earlier) \<and> learner \<noteq> mature \<and> \<not> (\<forall>p. hasCharity p earlier \<longrightarrow> hasCharity p later)"
  using assms by metis

lemma a_common_visible_act_of_confession_can_proceed_from_different_inward_roots:
  fixes humble proud :: "'act"
    and confession :: "'form"
    and appearance :: "'act \<Rightarrow> 'form"
    and fromCharity fromPride good :: "'act \<Rightarrow> bool"
  assumes outward: "appearance humble = confession \<and> appearance proud = confession"
    and motives: "fromCharity humble \<and> fromPride proud"
    and fruit: "\<forall>a. fromCharity a \<longrightarrow> good a"
    and vainglory: "\<forall>a. fromPride a \<longrightarrow> \<not> good a"
  shows "appearance humble = appearance proud \<and> (good humble \<and> \<not> good proud) \<and> \<not> (\<forall>a b. appearance a = appearance b \<longrightarrow> (good a \<longleftrightarrow> good b))"
  using assms by metis

lemma charitys_presence_in_both_states_does_not_entail_its_uninterrupted_possession_by_every_person:
  fixes disciple blessed :: "'person"
    and way glory :: "'stage"
    and loves :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes journey: "loves disciple way"
    and arrival: "loves blessed glory"
    and fall: "\<not> loves disciple glory"
  shows "((\<exists>p. loves p way) \<and> (\<exists>p. loves p glory)) \<and> disciple \<noteq> blessed \<and> \<not> (\<forall>p. loves p way \<longrightarrow> loves p glory)"
  using assms by metis

lemma the_two_opposed_roots_exclude_a_grave_fault_while_charity_is_present_and_allow_a_later_fall:
  fixes earlier later :: "'time"
    and charity rulingCupidity graveFault :: "'time \<Rightarrow> bool"
  assumes beginning: "charity earlier"
    and lapse: "graveFault later"
    and source: "\<forall>t. graveFault t \<longrightarrow> rulingCupidity t"
    and opposed: "\<forall>t. rulingCupidity t \<longrightarrow> \<not> charity t"
  shows "(\<forall>t. charity t \<longrightarrow> \<not> graveFault t) \<and> (charity earlier \<and> \<not> charity later) \<and> earlier \<noteq> later"
  using assms by metis

lemma a_changed_exercise_of_knowledge_and_the_abiding_form_of_love_differ_from_the_cessation_of_faith_and_hope:
  fixes way glory :: "'stage"
    and love imperfectLove knowledge partialKnowledge faith hope properLove :: "'stage \<Rightarrow> bool"
  assumes journey: "love way \<and> imperfectLove way"
    and arrival: "love glory \<and> \<not> imperfectLove glory"
    and knowing: "knowledge way \<and> knowledge glory"
    and cognition: "partialKnowledge way \<and> \<not> partialKnowledge glory"
    and theological: "faith way \<and> hope way"
    and fulfilment: "\<not> faith glory \<and> \<not> hope glory"
    and objectOfLove: "properLove way \<and> properLove glory"
  shows "(love way \<and> love glory \<and> properLove way \<and> properLove glory) \<and> (knowledge way \<and> knowledge glory \<and> partialKnowledge way \<and> \<not> partialKnowledge glory) \<and> ((faith way \<and> \<not> faith glory) \<and> (hope way \<and> \<not> hope glory)) \<and> \<not> (\<forall>t. love t \<longrightarrow> imperfectLove t)"
proof -
 have abiding: "(love way \<and> love glory) \<and> \<not> (\<forall>t. love t \<longrightarrow> imperfectLove t)"
   by (rule abiding_love_can_lose_its_imperfection_without_the_love_itself_ceasing[where way=way and glory=glory and love=love and imperfect=imperfectLove, OF journey arrival])
 show ?thesis using abiding knowing cognition theological fulfilment objectOfLove by blast
qed

lemma gregory_traces_fear_of_losing_a_worldly_good_to_attachment_to_that_good:
  fixes seeker detached :: "'person"
    and gain :: "'object"
    and worldly :: "'object \<Rightarrow> bool"
    and seeks fearsLoss :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
  assumes temporal: "worldly gain"
    and attached: "seeks seeker gain"
    and mercenaryFear: "\<forall>p. seeks p gain \<longrightarrow> fearsLoss p gain"
    and objectOfFear: "\<forall>p x. worldly x \<longrightarrow> fearsLoss p x \<longrightarrow> seeks p x"
    and heavenly: "\<forall>x. worldly x \<longrightarrow> \<not> seeks detached x"
  shows "fearsLoss seeker gain \<and> (\<forall>x. worldly x \<longrightarrow> \<not> fearsLoss detached x) \<and> seeker \<noteq> detached"
  using assms by metis

lemma the_persecutors_power_to_threaten_temporal_harm_does_not_extend_to_the_eternal_good:
  fixes persecutor :: "'agent"
    and prison finalPenalty :: "'harm"
    and threatens canInflict :: "'agent \<Rightarrow> 'harm \<Rightarrow> bool"
    and temporal :: "'harm \<Rightarrow> bool"
  assumes threat: "threatens persecutor prison"
    and power: "canInflict persecutor prison"
    and limit: "\<forall>x. canInflict persecutor x \<longrightarrow> temporal x"
    and eternal: "\<not> temporal finalPenalty"
  shows "(threatens persecutor prison \<and> canInflict persecutor prison) \<and> \<not> canInflict persecutor finalPenalty \<and> prison \<noteq> finalPenalty \<and> \<not> (\<forall>x. canInflict persecutor x)"
  using assms by metis

lemma deserting_a_brother_in_need_tests_the_present_claim_of_fidelity_without_revoking_every_earlier_love:
  fixes unfaithful disciple :: "'person"
    and abandonsInNeed professionFeigned justNow hasCharity perseveres finallyGood broughtToBeatitude :: "'person \<Rightarrow> bool"
  assumes desertion: "abandonsInNeed unfaithful"
    and testOfFriendship: "\<forall>p. abandonsInNeed p \<longrightarrow> professionFeigned p"
    and justice: "justNow disciple"
    and possession: "\<forall>p. justNow p \<longrightarrow> hasCharity p"
    and endState: "\<not> finallyGood disciple"
    and completion: "\<forall>p. perseveres p \<longrightarrow> finallyGood p"
    and endOfCharity: "\<forall>p. broughtToBeatitude p \<longrightarrow> finallyGood p"
  shows "professionFeigned unfaithful \<and> (hasCharity disciple \<and> \<not> broughtToBeatitude disciple) \<and> \<not> (\<forall>p. \<not> broughtToBeatitude p \<longrightarrow> \<not> hasCharity p)"
proof -
 have earlier: "(hasCharity disciple \<and> \<not> broughtToBeatitude disciple) \<and> \<not> (\<forall>p. hasCharity p \<longrightarrow> broughtToBeatitude p) \<and> \<not> (\<forall>p. hasCharity p \<longrightarrow> perseveres p)"
   by (rule once_possessed_charity_can_be_real_without_bringing_its_possessor_to_beatitude[where disciple=disciple and justNow=justNow and hasCharity=hasCharity and perseveres=perseveres and finallyGood=finallyGood and broughtToBeatitude=broughtToBeatitude, OF justice possession endState completion endOfCharity])
 show ?thesis using earlier desertion testOfFriendship by blast
qed

lemma the_spirits_abiding_in_the_son_is_distinguished_from_both_kinds_of_assistance_in_a_saint:
  fixes son saint :: "'person"
    and ordinary :: "'stage"
    and sustainsVirtue enablesSign :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes fullness: "\<forall>t. sustainsVirtue son t \<and> enablesSign son t"
    and abides: "\<forall>t. sustainsVirtue saint t"
    and withdrawn: "\<not> enablesSign saint ordinary"
  shows "(sustainsVirtue son ordinary \<and> sustainsVirtue saint ordinary) \<and> (enablesSign son ordinary \<and> \<not> enablesSign saint ordinary) \<and> son \<noteq> saint \<and> \<not> (\<forall>t. sustainsVirtue saint t \<longrightarrow> enablesSign saint t)"
proof -
 have comparison: "(\<exists>t. sustainsVirtue saint t \<and> \<not> enablesSign saint t) \<and> \<not> (\<forall>t. sustainsVirtue saint t \<longrightarrow> enablesSign saint t)"
  by (rule the_spirits_continuing_assistance_does_not_require_continuous_miraculous_power[where ordinary=ordinary and sustainsVirtue="sustainsVirtue saint" and enablesSign="enablesSign saint", OF abides withdrawn])
 show ?thesis using comparison fullness abides withdrawn by metis
qed

lemma neither_prophetic_power_nor_the_absence_of_an_outward_sign_settles_whether_charity_is_present:
  fixes saul saint :: "'person"
    and prophesies unjust charitablyLives :: "'person \<Rightarrow> bool"
  assumes saulProphecy: "prophesies saul"
    and pursuit: "unjust saul"
    and opposition: "\<forall>p. unjust p \<longrightarrow> \<not> charitablyLives p"
    and virtue: "charitablyLives saint"
    and withdrawn: "\<not> prophesies saint"
  shows "(prophesies saul \<and> \<not> charitablyLives saul) \<and> (charitablyLives saint \<and> \<not> prophesies saint) \<and> \<not> (\<forall>p. prophesies p \<longrightarrow> charitablyLives p) \<and> \<not> (\<forall>p. charitablyLives p \<longrightarrow> prophesies p)"
  using assms by metis

lemma the_single_charity_by_which_people_love_god_does_not_make_their_participation_equal:
  fixes first second :: "'person"
    and spirit :: "'gift"
    and received :: "'person \<Rightarrow> 'gift"
    and participation :: "'person \<Rightarrow> nat"
    and movesToLoveGod :: "'gift \<Rightarrow> 'person \<Rightarrow> bool"
  assumes identity: "\<forall>x. received x = spirit"
    and distinct: "participation first < participation second"
    and movement: "\<forall>x. movesToLoveGod (received x) x"
  shows "(movesToLoveGod spirit first \<and> movesToLoveGod spirit second) \<and> received first = received second \<and> \<not> (\<forall>x y. received x = received y \<longrightarrow> participation x = participation y)"
proof -
 have unequal: "participation first \<noteq> participation second" using distinct by simp
 have previous: "received first = received second \<and> \<not> (\<forall>x y. received x = received y \<longrightarrow> participation x = participation y)"
   by (rule same_charity_unequally_received[where first=first and second=second and spirit=spirit and gift=received and measure=participation, OF identity unequal])
 show ?thesis using previous identity movement by metis
qed

lemma the_hierarchy_of_recipients_can_be_strict_although_the_source_of_the_gifts_is_one:
  fixes creature rational member son :: "'recipient"
    and orderOfGood :: "'recipient \<Rightarrow> nat"
    and source :: "'recipient \<Rightarrow> 'love"
    and oneLove :: "'love"
  assumes rationalGood: "orderOfGood creature < orderOfGood rational"
    and membership: "orderOfGood rational < orderOfGood member"
    and uniqueSon: "orderOfGood member < orderOfGood son"
    and unity: "\<forall>x. source x = oneLove"
  shows "(orderOfGood creature < orderOfGood son \<and> orderOfGood rational < orderOfGood son) \<and> source creature = source son \<and> \<not> (\<forall>x y. source x = source y \<longrightarrow> orderOfGood x = orderOfGood y)"
proof -
 have intermediate: "orderOfGood rational < orderOfGood son" using membership uniqueSon by simp
 have extremes: "orderOfGood creature < orderOfGood son" using rationalGood intermediate by simp
 have unequal: "orderOfGood creature \<noteq> orderOfGood son" using extremes by simp
 have common: "source creature = source son \<and> \<not> (\<forall>x y. source x = source y \<longrightarrow> orderOfGood x = orderOfGood y)"
   by (rule unequal_gifts_do_not_require_distinct_intrinsic_loves[where first=creature and second=son and gift=orderOfGood and source=source and divineLove=oneLove, OF unequal unity])
 show ?thesis using common extremes intermediate by blast
qed

lemma receiving_a_greater_remedy_can_manifest_greater_need_without_entailing_superiority_to_the_holy_angels:
  fixes human holyAngel :: "'recipient"
    and remedy need naturalRank finalBlessing :: "'recipient \<Rightarrow> nat"
  assumes medicine: "remedy holyAngel < remedy human"
    and illness: "need holyAngel < need human"
    and creation: "naturalRank human < naturalRank holyAngel"
    and promise: "finalBlessing human = finalBlessing holyAngel"
  shows "(remedy holyAngel < remedy human \<and> need holyAngel < need human) \<and> \<not> (naturalRank holyAngel < naturalRank human) \<and> \<not> (finalBlessing holyAngel < finalBlessing human) \<and> \<not> (\<forall>x y. remedy x < remedy y \<longrightarrow> naturalRank x < naturalRank y)"
  using assms by (auto; fastforce)

lemma being_reconciled_in_time_can_manifest_an_antecedent_divine_love_for_the_very_person_reconciled:
  fixes before after :: "'time"
    and loved reconciled :: "'time \<Rightarrow> bool"
  assumes election: "loved before"
    and former: "\<not> reconciled before"
    and redemption: "reconciled after"
    and constancy: "\<forall>t u. loved t \<longrightarrow> loved u"
  shows "(loved before \<and> \<not> reconciled before) \<and> (loved after \<and> reconciled after) \<and> \<not> (\<forall>t. loved t \<longrightarrow> reconciled t)"
  using assms by blast

lemma the_light_can_remain_the_same_while_its_effect_on_the_healed_eye_changes:
  fixes before after :: "'time"
    and lightAt :: "'time \<Rightarrow> 'light"
    and findsGentle eyeHealthy :: "'time \<Rightarrow> bool"
  assumes constancy: "\<forall>t. lightAt t = lightAt before"
    and sick: "\<not> eyeHealthy before"
    and cure: "eyeHealthy after"
    and response: "\<forall>t. findsGentle t \<longleftrightarrow> eyeHealthy t"
  shows "(\<not> findsGentle before \<and> findsGentle after) \<and> lightAt before = lightAt after \<and> \<not> (\<forall>t u. lightAt t = lightAt u \<longrightarrow> (findsGentle t \<longleftrightarrow> findsGentle u))"
proof -
 have harsh: "\<not> findsGentle before" using sick response by blast
 have gentle: "findsGentle after" using cure response by blast
 have change: "(\<not> findsGentle before \<and> findsGentle after) \<and> lightAt before = lightAt after"
   using a_new_effect_of_love_does_not_require_a_new_intrinsic_act_of_loving[where before=before and after=after and intrinsic=lightAt and receives=findsGentle, OF constancy harsh gentle] by blast
 show ?thesis using change by blast
qed

lemma love_for_a_created_nature_does_not_entail_election_to_justification_and_glory:
  fixes person :: "'person"
    and created approvedAsMade elected destinedForCrown :: "'person \<Rightarrow> bool"
  assumes work: "created person"
    and approval: "\<forall>p. created p \<longrightarrow> approvedAsMade p"
    and reprobation: "\<not> elected person"
    and predestination: "\<forall>p. destinedForCrown p \<longrightarrow> elected p"
  shows "(approvedAsMade person \<and> \<not> destinedForCrown person) \<and> \<not> (\<forall>p. approvedAsMade p \<longrightarrow> elected p) \<and> \<not> (\<forall>p. created p \<longrightarrow> destinedForCrown p)"
  using assms by blast

lemma the_fathers_love_of_adopted_members_as_he_loves_his_son_does_not_entail_equal_sonship:
  fixes member son :: "'person"
    and adopted onlyBegotten lovedInSon loved :: "'person \<Rightarrow> bool"
  assumes grace: "adopted member"
    and natural: "onlyBegotten son"
    and adoption: "\<forall>p. adopted p \<longrightarrow> lovedInSon p"
    and love: "\<forall>p. lovedInSon p \<longrightarrow> loved p"
    and unique: "\<forall>p. adopted p \<longrightarrow> \<not> onlyBegotten p"
  shows "(loved member \<and> \<not> onlyBegotten member) \<and> member \<noteq> son \<and> \<not> (\<forall>p. lovedInSon p \<longrightarrow> onlyBegotten p)"
  using assms by metis

end
