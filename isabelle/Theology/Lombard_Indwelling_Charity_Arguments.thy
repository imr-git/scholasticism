theory Lombard_Indwelling_Charity_Arguments
  imports Lombard_Visible_Mission_Arguments
begin

lemma loving_the_charity_of_neighbor_love_reaches_god_on_lombards_reading:
  fixes lover :: "'person"
    and neighbor charity god :: "'object"
    and loves :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
  assumes neighborLove: "loves lover neighbor"
    and reflects: "\<forall>p. loves p neighbor \<longrightarrow> loves p charity"
    and identification: "charity = god"
  shows "loves lover god"
  using assms by metis

lemma a_gift_without_charity_lacks_the_specified_unitive_effect:
  fixes p :: "'recipient"
    and otherGifts charity united :: "'recipient \<Rightarrow> bool"
  assumes gifts: "otherGifts p"
    and absence: "\<not> charity p"
    and necessity: "\<forall>q. united q \<longrightarrow> charity q"
  shows "otherGifts p \<and> \<not> united p"
  using assms by metis

lemma universal_presence_need_not_include_sanctifying_possession:
  fixes recipient :: "'person"
    and present possesses lovesGod :: "'person \<Rightarrow> bool"
  assumes everywhere: "present recipient"
    and absence: "\<not> lovesGod recipient"
    and possession: "\<forall>p. possesses p \<longrightarrow> lovesGod p"
  shows "\<exists>p. present p \<and> \<not> possesses p"
  using assms by metis

lemma two_graces_can_be_requested_without_exceeding_the_master_in_either:
  fixes prophecy miracles :: "'gift"
    and masterHas requested :: "'gift \<Rightarrow> bool"
  assumes distinct: "prophecy \<noteq> miracles"
    and one: "requested prophecy \<and> masterHas prophecy"
    and two: "requested miracles \<and> masterHas miracles"
  shows "\<exists>g h. g \<noteq> h \<and> (requested g \<and> masterHas g) \<and> (requested h \<and> masterHas h)"
  using assms by metis

lemma two_reasons_for_naming_charity_do_not_require_two_charities:
  fixes godLoves makesUsLove :: "'ground"
    and one :: "'charity"
    and denotes :: "'ground \<Rightarrow> 'charity"
  assumes grounds: "godLoves \<noteq> makesUsLove"
    and first: "denotes godLoves = one"
    and second: "denotes makesUsLove = one"
  shows "\<not> (\<forall>a b. denotes a = denotes b \<longrightarrow> a = b)"
  using assms by metis

lemma temporal_self_giving_does_not_imply_self_origin:
  fixes spirit :: "'person"
    and givesToUs originatesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes gift: "givesToUs spirit spirit"
    and irreflexive: "\<forall>p. \<not> originatesFrom p p"
  shows "\<not> (\<forall>p q. givesToUs p q \<longrightarrow> originatesFrom p q)"
  using assms by metis

lemma causing_an_act_does_not_make_the_cause_the_mutable_act:
  fixes spirit act :: "'being"
    and changes :: "'being \<Rightarrow> bool"
    and causes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes mover: "causes spirit act"
    and movement: "changes act"
    and divine: "\<not> changes spirit"
  shows "causes spirit act \<and> spirit \<noteq> act"
  using assms by metis

lemma common_divine_agency_need_not_give_the_same_mediation:
  fixes believing loving :: "'act"
    and spiritEffects mediated :: "'act \<Rightarrow> bool"
  assumes faith: "spiritEffects believing \<and> mediated believing"
    and charity: "spiritEffects loving \<and> \<not> mediated loving"
  shows "(\<exists>a. spiritEffects a \<and> mediated a) \<and> (\<exists>a. spiritEffects a \<and> \<not> mediated a)"
  using assms by metis

lemma the_common_operation_yields_self_giving_without_making_the_spirit_his_own_source:
  fixes father son spirit :: "'person"
    and giving :: "'work"
    and performs :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and givenByWork :: "'work \<Rightarrow> 'person"
    and originatesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes sharedAct: "performs father giving \<and> performs son giving"
    and common: "\<forall>w. performs father w \<longrightarrow> performs son w \<longrightarrow> performs spirit w"
    and recipient: "givenByWork giving = spirit"
    and irreflexive: "\<forall>p. \<not> originatesFrom p p"
  shows "(\<exists>w. performs spirit w \<and> givenByWork w = spirit) \<and> \<not> originatesFrom spirit spirit"
proof -
  have gift: "\<exists>w. performs spirit w \<and> givenByWork w = spirit"
    by (rule the_spirits_self_giving_follows_from_the_common_external_operation[where father=father and son=son and spirit=spirit and giving=giving and performs=performs and givenByWork=givenByWork, OF sharedAct common recipient])
  show ?thesis using gift irreflexive by blast
qed

lemma two_unsurpassed_gifts_are_identical_if_distinct_gifts_admit_strict_comparison:
  fixes charity spirit :: "'gift"
    and greater :: "'gift \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes first: "\<forall>g. \<not> greater g charity"
    and second: "\<forall>g. \<not> greater g spirit"
  shows "charity = spirit \<longleftrightarrow> (charity \<noteq> spirit \<longrightarrow> greater charity spirit \<or> greater spirit charity)"
  using assms by metis

lemma identifying_the_gift_by_indwelling_requires_a_distinguishing_effect:
  fixes spirit charity :: "'gift"
    and mutualIndwelling :: "'effect"
    and effects :: "'gift \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes spiritual: "effects spirit mutualIndwelling"
    and charitable: "effects charity mutualIndwelling"
    and properGift: "\<forall>x. effects x mutualIndwelling \<longrightarrow> x = spirit"
  shows "charity = spirit \<and> (\<forall>x. effects x mutualIndwelling \<longleftrightarrow> x = charity)"
  using assms by metis

lemma the_psalms_possessive_naming_does_not_by_itself_supply_the_sense_of_johns_predication:
  fixes patience hope charity spirit :: "'text"
    and form :: "'text \<Rightarrow> 'form"
    and merelyCausal direct :: "'text \<Rightarrow> bool"
  assumes psalm: "merelyCausal patience"
    and parallel: "form hope = form patience"
    and gospel: "direct spirit"
    and parallelJohn: "form charity = form spirit"
    and contrast: "form spirit \<noteq> form patience"
    and likeLanguage: "\<forall>x y. form x = form y \<longrightarrow> (merelyCausal y \<longrightarrow> merelyCausal x) \<and> (direct y \<longrightarrow> direct x)"
    and exclusive: "\<forall>x. direct x \<longrightarrow> \<not> merelyCausal x"
  shows "merelyCausal hope \<and> direct charity \<and> \<not> merelyCausal charity \<and> form charity \<noteq> form hope"
  using assms by metis

lemma absence_of_fraternal_love_excludes_abiding_under_the_johannine_interpretation:
  fixes lovesBrother inCharity inGod :: "'person \<Rightarrow> bool"
  assumes fraternal: "\<forall>p. inCharity p \<longrightarrow> lovesBrother p"
    and abiding: "\<forall>p. inGod p \<longrightarrow> inCharity p"
  shows "\<forall>p. \<not> lovesBrother p \<longrightarrow> \<not> inCharity p \<and> \<not> inGod p"
  using assms by metis

lemma the_inward_love_can_be_better_known_than_the_brother_on_lombards_identification:
  fixes brother charity god :: "'object"
    and moreCertain :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes inward: "moreCertain charity brother"
    and identification: "charity = god"
    and strict: "\<forall>x. \<not> moreCertain x x"
  shows "moreCertain god brother \<and> god \<noteq> brother"
  using assms by metis

lemma different_shares_of_created_gifts_can_accompany_one_personal_gift:
  fixes first second :: "'recipient"
    and spirit :: "'gift"
    and personal :: "'recipient \<Rightarrow> 'gift"
    and share :: "'recipient \<Rightarrow> nat"
  assumes one: "personal first = spirit"
    and other: "personal second = spirit"
    and measure: "share first \<noteq> share second"
  shows "first \<noteq> second \<and> personal first = personal second \<and> \<not> (\<forall>x y. personal x = personal y \<longrightarrow> share x = share y)"
  using assms by metis

lemma the_spirits_effective_gift_of_charity_distinguishes_proper_possession_from_the_presence_of_other_gifts:
  fixes recipient gifted :: "'person"
    and gifts charity united proper lovesGod lovesNeighbor :: "'person \<Rightarrow> bool"
  assumes effective: "charity recipient"
    and fruits: "\<forall>p. charity p \<longrightarrow> lovesGod p \<and> lovesNeighbor p"
    and having: "\<forall>p. proper p \<longleftrightarrow> charity p"
    and otherGifts: "gifts gifted"
    and absent: "\<not> charity gifted"
    and unionRule: "\<forall>p. united p \<longrightarrow> charity p"
  shows "(proper recipient \<and> lovesGod recipient \<and> lovesNeighbor recipient) \<and> (gifts gifted \<and> \<not> united gifted \<and> \<not> proper gifted) \<and> recipient \<noteq> gifted"
proof -
  have limit: "gifts gifted \<and> \<not> united gifted"
    by (rule a_gift_without_charity_lacks_the_specified_unitive_effect[where p=gifted and otherGifts=gifts and charity=charity and united=united, OF otherGifts absent unionRule])
  show ?thesis using effective fruits having limit absent by metis
qed

lemma the_charity_that_moves_a_person_to_love_is_on_lombards_reading_a_divine_object_of_reflexive_love:
  fixes charity spirit :: "'gift"
    and lover :: "'recipient"
    and giftOfAbiding divine :: "'gift \<Rightarrow> bool"
    and movesToLove isSent lovesGift :: "'recipient \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes loveWitness: "giftOfAbiding charity"
    and spiritWitness: "giftOfAbiding spirit"
    and oneGift: "\<forall>x y. giftOfAbiding x \<longrightarrow> giftOfAbiding y \<longrightarrow> x = y"
    and godhead: "divine spirit"
    and fruit: "movesToLove lover charity"
    and mission: "\<forall>p g. movesToLove p g \<longrightarrow> isSent p g"
    and reflection: "lovesGift lover charity"
  shows "isSent lover spirit \<and> lovesGift lover spirit \<and> (\<exists>g. divine g \<and> isSent lover g \<and> lovesGift lover g)"
proof -
 have identity: "charity = spirit"
    by (rule johns_identification_of_the_one_gift_connects_love_and_spirit[where love=charity and spirit=spirit and designatedAsGiftOfAbiding=giftOfAbiding, OF loveWitness spiritWitness oneGift])
 show ?thesis using identity fruit mission reflection godhead by blast
qed

lemma the_spirit_who_is_temporally_given_by_all_three_can_be_received_as_a_new_gift_where_he_was_already_present:
  fixes father son spirit :: "'person"
    and giving :: "'work"
    and receiver :: "'recipient"
    and before after :: "'stage"
    and performs :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and giftOf :: "'work \<Rightarrow> 'person"
    and present localArrival :: "'recipient \<Rightarrow> bool"
    and madeLover received :: "'recipient \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes shared: "performs father giving \<and> performs son giving"
    and common: "\<forall>w. performs father w \<longrightarrow> performs son w \<longrightarrow> performs spirit w"
    and given: "giftOf giving = spirit"
    and everywhere: "\<forall>x. present x"
    and arrival: "\<forall>x. localArrival x \<longrightarrow> \<not> present x"
    and formerly: "\<not> madeLover receiver before"
    and now: "madeLover receiver after"
    and meaning: "\<forall>x t. received x t \<longleftrightarrow> madeLover x t"
  shows "(\<exists>w. performs spirit w \<and> giftOf w = spirit) \<and> (present receiver \<and> \<not> localArrival receiver) \<and> (\<not> received receiver before \<and> received receiver after) \<and> before \<noteq> after"
proof -
 note selfGift = the_spirits_self_giving_follows_from_the_common_external_operation[where father=father and son=son and spirit=spirit and giving=giving and performs=performs and givenByWork=giftOf, OF shared common given]
 note noTravel = an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place[where destination=receiver and alreadyPresent=present and newlyArrives=localArrival, OF everywhere arrival]
 show ?thesis using selfGift noTravel everywhere formerly now meaning by metis
qed

lemma a_difference_of_direction_between_the_two_acts_of_love_does_not_alone_determine_whether_their_principle_is_one:
  fixes god human :: "'person"
    and divineLove humanLove :: "'act"
    and agent beloved :: "'act \<Rightarrow> 'person"
    and ground :: "'act \<Rightarrow> 'principle"
  assumes distinct: "god \<noteq> human"
    and outward: "agent divineLove = god \<and> beloved divineLove = human"
    and returning: "agent humanLove = human \<and> beloved humanLove = god"
  shows "divineLove \<noteq> humanLove \<and> ((\<forall>a b. ground a = ground b \<longrightarrow> agent a = agent b \<and> beloved a = beloved b) \<longrightarrow> ground divineLove \<noteq> ground humanLove) \<and> (ground divineLove = ground humanLove \<longrightarrow> \<not> (\<forall>a b. ground a = ground b \<longrightarrow> beloved a = beloved b))"
  using assms by metis

lemma the_movement_toward_god_and_the_neighbor_is_created_without_identifying_its_divine_mover_with_that_movement:
  fixes spirit act :: "'being"
    and god neighbor :: "'person"
    and changes created :: "'being \<Rightarrow> bool"
    and causes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and lovesFor :: "'being \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes move: "causes spirit act"
    and inTime: "changes act"
    and unchanging: "\<not> changes spirit"
    and creaturely: "\<forall>x. changes x \<longrightarrow> created x"
    and divine: "\<not> created spirit"
    and enjoys: "lovesFor act god god"
    and forGod: "lovesFor act neighbor god"
  shows "(created act \<and> \<not> created spirit \<and> spirit \<noteq> act) \<and> (lovesFor act god god \<and> lovesFor act neighbor god) \<and> \<not> (\<forall>x y. causes x y \<longrightarrow> created y \<longrightarrow> created x)"
proof -
 note distinction = causing_an_act_does_not_make_the_cause_the_mutable_act[where spirit=spirit and act=act and changes=changes and causes=causes, OF move inTime unchanging]
 show ?thesis using distinction inTime creaturely divine enjoys forGod by blast
qed

lemma the_masters_examples_of_faith_and_hope_locate_the_dispute_about_charity_in_the_intervening_virtue:
  fixes belief hope love :: "'act"
    and faithVirtue hopeVirtue :: "'virtue"
    and worked :: "'act \<Rightarrow> bool"
    and through :: "'act \<Rightarrow> 'virtue \<Rightarrow> bool"
  assumes beliefWorked: "worked belief"
    and hopeWorked: "worked hope"
    and loveWorked: "worked love"
    and faith: "through belief faithVirtue"
    and expectation: "through hope hopeVirtue"
    and immediate: "\<forall>h. \<not> through love h"
  shows "(worked belief \<and> worked hope \<and> worked love) \<and> (belief \<noteq> love \<and> hope \<noteq> love) \<and> (\<exists>a. worked a \<and> (\<exists>h. through a h) \<and> (\<exists>a. worked a \<and> \<not> (\<exists>h. through a h)))"
proof -
 have mediatedFaith: "\<exists>h. through belief h" using faith by blast
 have noHabit: "\<not> (\<exists>h. through love h)" using immediate by blast
 note modes = common_divine_agency_need_not_give_the_same_mediation[where believing=belief and loving=love and spiritEffects=worked and mediated="\<lambda>a. \<exists>h. through a h", OF conjI[OF beliefWorked mediatedFaith] conjI[OF loveWorked noHabit]]
 show ?thesis using modes beliefWorked hopeWorked loveWorked faith expectation immediate by blast
qed

lemma the_absence_of_possessions_to_distribute_or_of_an_occasion_for_martyrdom_does_not_bar_the_end_ascribed_to_charity:
  fixes gifted poor :: "'person"
    and gifts charity kingdom means distributes trial martyrdom :: "'person \<Rightarrow> bool"
  assumes otherGifts: "gifts gifted"
    and withoutLove: "\<not> charity gifted"
    and needed: "\<forall>p. kingdom p \<longrightarrow> charity p"
    and love: "charity poor"
    and leads: "\<forall>p. charity p \<longrightarrow> kingdom p"
    and noProperty: "\<not> means poor"
    and giving: "\<forall>p. distributes p \<longrightarrow> means p"
    and noOccasion: "\<not> trial poor"
    and dying: "\<forall>p. martyrdom p \<longrightarrow> trial p"
  shows "(gifts gifted \<and> \<not> kingdom gifted) \<and> (kingdom poor \<and> \<not> distributes poor \<and> \<not> martyrdom poor) \<and> poor \<noteq> gifted \<and> \<not> (\<forall>p. kingdom p \<longrightarrow> distributes p \<or> martyrdom p)"
proof -
 note first = a_gift_without_charity_lacks_the_specified_unitive_effect[where p=gifted and otherGifts=gifts and charity=charity and united=kingdom, OF otherGifts withoutLove needed]
 have reaches: "kingdom poor" using love leads by blast
 have lacks: "\<not> distributes poor" "\<not> martyrdom poor" using noProperty giving noOccasion dying by blast+
 show ?thesis using first reaches lacks love withoutLove by blast
qed

lemma two_believers_can_share_assent_without_sharing_the_salutary_use_given_by_charity:
  fixes loving trembling :: "'believer"
    and assents charity worksThroughLove avails :: "'believer \<Rightarrow> bool"
  assumes first: "assents loving \<and> charity loving"
    and other: "assents trembling \<and> \<not> charity trembling"
    and active: "\<forall>p. assents p \<longrightarrow> charity p \<longrightarrow> worksThroughLove p"
    and benefit: "\<forall>p. worksThroughLove p \<longrightarrow> avails p"
    and necessary: "\<forall>p. avails p \<longrightarrow> charity p"
  shows "(assents loving \<and> assents trembling) \<and> (worksThroughLove loving \<and> avails loving \<and> \<not> avails trembling \<and> \<not> worksThroughLove trembling) \<and> \<not> (\<forall>p. assents p \<longrightarrow> avails p)"
proof -
 have fact: "worksThroughLove loving" using first active by blast
 have has: "assents trembling" and absent: "\<not> charity trembling" using other by blast+
 note second = a_gift_without_charity_lacks_the_specified_unitive_effect[where p=trembling and otherGifts=assents and charity=charity and united=avails, OF has absent necessary]
 show ?thesis using first second fact benefit by blast
qed

lemma the_proper_name_of_the_personal_gift_and_the_indwelling_of_the_whole_trinity_have_different_extensions:
  fixes father son spirit :: "'divine"
    and person :: "'recipient"
    and given :: "'divine \<Rightarrow> 'recipient \<Rightarrow> bool"
    and charity :: "'recipient \<Rightarrow> bool"
    and dwells :: "'divine \<Rightarrow> 'recipient \<Rightarrow> bool"
    and properName :: "'divine \<Rightarrow> bool"
  assumes gift: "given spirit person"
    and effect: "\<forall>r. given spirit r \<longrightarrow> charity r"
    and indwelling: "\<forall>r. charity r \<longrightarrow> dwells father r \<and> dwells son r \<and> dwells spirit r"
    and proper: "\<forall>p. properName p \<longleftrightarrow> p = spirit"
    and distinction: "father \<noteq> spirit \<and> son \<noteq> spirit"
  shows "(charity person \<and> dwells father person \<and> dwells son person \<and> dwells spirit person) \<and> (properName spirit \<and> \<not> properName father \<and> \<not> properName son) \<and> \<not> (\<forall>p. dwells p person \<longrightarrow> properName p)"
  using assms by metis

lemma augustines_bond_of_holiness_unites_angel_and_human_servant_to_each_other_and_subordinates_both_to_charity:
  fixes angel servant :: "'person"
    and goodAngel serves bonded subjectToLove :: "'person \<Rightarrow> bool"
    and joined :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes angelic: "goodAngel angel"
    and human: "serves servant"
    and bond: "\<forall>x. goodAngel x \<or> serves x \<longrightarrow> bonded x"
    and union: "\<forall>x y. bonded x \<longrightarrow> bonded y \<longrightarrow> joined x y"
    and order: "\<forall>x. bonded x \<longrightarrow> subjectToLove x"
  shows "joined angel servant \<and> subjectToLove angel \<and> subjectToLove servant"
using assms by auto

lemma johns_promise_about_fraternal_love_reaches_perfection_through_light_and_the_absence_of_stumbling:
  fixes person :: "'person"
    and lovesBrother inLight stumbles perfect :: "'person \<Rightarrow> bool"
  assumes love: "lovesBrother person"
    and john: "\<forall>p. lovesBrother p \<longrightarrow> inLight p \<and> \<not> stumbles p"
    and perfection: "\<forall>p. \<not> stumbles p \<longrightarrow> perfect p"
  shows "inLight person \<and> perfect person \<and> \<not> stumbles person"
using assms by auto

lemma the_two_commands_of_love_are_inseparable_on_augustines_reading_of_the_seen_brother_and_unseen_god:
  fixes person :: "'person"
    and brother charity god :: "'object"
    and loves :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
  assumes reflexiveLove: "\<forall>p. loves p brother \<longrightarrow> loves p charity"
    and divine: "charity = god"
    and unseen: "\<forall>p. \<not> loves p brother \<longrightarrow> \<not> loves p god"
  shows "loves person brother \<longleftrightarrow> loves person god"
proof
 assume fraternal: "loves person brother"
 show "loves person god" by (rule loving_the_charity_of_neighbor_love_reaches_god_on_lombards_reading[OF fraternal reflexiveLove divine])
next
 assume "loves person god"
 then show "loves person brother" using unseen by blast
qed

lemma proper_personal_naming_of_the_spirit_is_consistent_with_charity_as_a_common_essential_predicate:
  fixes father son spirit :: "'person"
    and essentialLove properLove :: "'person \<Rightarrow> bool"
  assumes common: "essentialLove father \<and> essentialLove son \<and> essentialLove spirit"
    and identity: "father \<noteq> spirit"
    and proper: "\<forall>p. properLove p \<longleftrightarrow> p = spirit"
  shows "properLove spirit \<and> (essentialLove father \<and> \<not> properLove father) \<and> essentialLove son \<and> \<not> (\<forall>p. essentialLove p \<longrightarrow> properLove p)"
using assms by auto

lemma the_spirit_as_proper_love_does_not_become_the_father_of_the_son_in_colossians:
  fixes son spirit fathersLove :: "'person"
    and divineLove :: "'person \<Rightarrow> bool"
    and sonOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes nature: "divineLove fathersLove"
    and colossians: "sonOf son fathersLove"
    and noPaternity: "\<not> sonOf son spirit"
  shows "fathersLove \<noteq> spirit \<and> \<not> (\<forall>p. divineLove p \<longrightarrow> p = spirit)"
using assms by auto

lemma johns_separate_statements_of_divine_origin_and_divine_predication_concern_one_fraternal_love_on_the_masters_reading:
  fixes fromClause identityClause :: "'object"
    and fromGod isGod :: "'object \<Rightarrow> bool"
  assumes origin: "fromGod fromClause"
    and predication: "isGod identityClause"
    and coreference: "fromClause = identityClause"
  shows "(fromGod fromClause \<and> isGod fromClause) \<and> \<not> (\<forall>x. fromGod x \<longrightarrow> \<not> isGod x)"
using assms by auto

lemma the_sanctifying_gift_moves_to_both_objects_of_love_and_so_excludes_a_self_sufficient_source_in_the_recipient:
  fixes p :: "'person"
    and given lovesGod lovesNeighbor fromGod selfSufficient :: "'person \<Rightarrow> bool"
  assumes gift: "given p"
    and kindles: "\<forall>x. given x \<longrightarrow> lovesGod x \<and> lovesNeighbor x"
    and source: "\<forall>x. lovesGod x \<longrightarrow> fromGod x"
    and unaided: "\<forall>x. selfSufficient x \<longrightarrow> \<not> fromGod x"
  shows "lovesGod p \<and> lovesNeighbor p \<and> fromGod p \<and> \<not> selfSufficient p"
using assms by auto

lemma increase_of_an_intrinsically_invariable_gift_is_contradictory_only_if_recipient_measure_is_made_an_intrinsic_measure:
  fixes early late :: "'stage"
    and spirit :: "'gift"
    and gift :: "'stage \<Rightarrow> 'gift"
    and degree :: "'stage \<Rightarrow> 'measure"
  assumes oneGift: "\<forall>s. gift s = spirit"
    and change: "degree early \<noteq> degree late"
  shows "gift early = gift late \<and> early \<noteq> late \<and> \<not> (\<forall>x y. gift x = gift y \<longrightarrow> degree x = degree y)"
proof -
 note previous = same_charity_unequally_received[where first=early and second=late and spirit=spirit and gift=gift and measure=degree, OF oneGift change]
 show ?thesis using previous change by auto
qed

lemma a_further_giving_to_one_who_already_loves_explains_why_the_promised_gift_does_not_require_unaided_love_before_it:
  fixes now later :: "'stage"
    and loves hasSpirit :: "'stage \<Rightarrow> bool"
    and measure :: "'stage \<Rightarrow> nat"
  assumes disciple: "loves now"
    and requires: "\<forall>s. loves s \<longrightarrow> hasSpirit s"
    and promise: "hasSpirit later"
    and increase: "measure now < measure later"
  shows "hasSpirit now \<and> hasSpirit later \<and> now \<noteq> later \<and> \<not> (loves now \<and> \<not> hasSpirit now)"
using assms by auto

lemma the_combination_of_two_prophetic_gifts_does_not_establish_a_double_degree_of_either_gift:
  fixes prophecy miracles :: "'gift"
    and master requested :: "'gift \<Rightarrow> bool"
    and intensity :: "'gift \<Rightarrow> nat"
  assumes distinct: "prophecy \<noteq> miracles"
    and first: "requested prophecy \<and> master prophecy"
    and second: "requested miracles \<and> master miracles"
  shows "(\<exists>g h. g \<noteq> h \<and> (requested g \<and> master g) \<and> (requested h \<and> master h)) \<and> (\<exists>disciple::'gift \<Rightarrow> nat. (\<forall>g. disciple g = intensity g) \<and> \<not> (\<exists>g. requested g \<and> intensity g < disciple g))"
proof -
 have both: "\<exists>g h. g \<noteq> h \<and> (requested g \<and> master g) \<and> (requested h \<and> master h)"
  by (rule two_graces_can_be_requested_without_exceeding_the_master_in_either[OF distinct first second])
 have example: "\<exists>disciple. (\<forall>g. disciple g = intensity g) \<and> \<not> (\<exists>g. requested g \<and> intensity g < disciple g)" by (rule exI[of _ intensity], simp)
 show ?thesis using both example by blast
qed

lemma the_natural_equality_of_the_only_begotten_and_the_gracious_union_of_humanity_distinguish_two_grounds_in_the_unmeasured_recipient:
  fixes equality unionWithWord :: "'respect"
    and byNature byGrace :: "'respect \<Rightarrow> bool"
  assumes sonship: "byNature equality \<and> \<not> byGrace equality"
    and assumption: "byGrace unionWithWord \<and> \<not> byNature unionWithWord"
  shows "equality \<noteq> unionWithWord \<and> \<not> (\<forall>x. byNature x \<longrightarrow> byGrace x) \<and> \<not> (\<forall>x. byGrace x \<longrightarrow> byNature x)"
using assms by auto

lemma a_finite_recipient_may_advance_toward_a_proper_measure_without_that_measure_governing_christs_reception:
  fixes believer christ :: "'recipient"
    and receives bounded :: "'recipient \<Rightarrow> bool"
    and before full :: "'recipient \<Rightarrow> nat"
  assumes disciple: "receives believer \<and> bounded believer"
    and completion: "before believer < full believer"
    and mediator: "receives christ \<and> \<not> bounded christ"
  shows "believer \<noteq> christ \<and> (\<exists>r. receives r \<and> bounded r \<and> before r < full r) \<and> \<not> (\<forall>r. receives r \<longrightarrow> bounded r)"
using assms by auto

lemma the_mission_of_the_son_and_the_pouring_of_charity_move_in_different_directions_without_requiring_two_principles_of_love:
  fixes god human :: "'person"
    and sending response :: "'act"
    and agent objectOf :: "'act \<Rightarrow> 'person"
    and principle :: "'act \<Rightarrow> 'principle"
  assumes persons: "god \<noteq> human"
    and divine: "agent sending = god \<and> objectOf sending = human"
    and humanAct: "agent response = human \<and> objectOf response = god"
    and common: "principle sending = principle response"
  shows "sending \<noteq> response \<and> (agent sending = objectOf response \<and> agent response = objectOf sending) \<and> \<not> (\<forall>a b. principle a = principle b \<longrightarrow> a = b)"
using assms by auto

lemma faith_given_by_the_spirit_differs_from_the_giver_whereas_the_personal_gift_is_both_given_and_giving:
  fixes faith spirit :: "'being"
    and giver :: "'being \<Rightarrow> bool"
    and gives origin :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes faithGift: "gives spirit faith \<and> \<not> giver faith"
    and personal: "giver spirit \<and> gives spirit spirit"
    and underived: "\<forall>p. \<not> origin p p"
  shows "(gives spirit faith \<and> faith \<noteq> spirit) \<and> \<not> (\<forall>x. gives spirit x \<longrightarrow> x \<noteq> spirit) \<and> \<not> (\<forall>p q. gives p q \<longrightarrow> origin p q)"
proof -
 note contrast = temporal_self_giving_does_not_imply_self_origin[where spirit=spirit and givesToUs=gives and originatesFrom=origin, OF personal[THEN conjunct2] underived]
 show ?thesis using faithGift personal contrast by auto
qed

lemma a_worldly_power_and_an_upright_disposition_fail_to_separate_from_god_on_different_grounds_in_augustines_reading_of_romans:
  fixes r :: "'reading"
    and worldly otherVirtue ownVirtue overcomes helps joins separates :: "'reading \<Rightarrow> bool"
  assumes cases: "worldly r \<or> otherVirtue r \<or> ownVirtue r"
    and power: "worldly r \<longrightarrow> \<not> overcomes r"
    and prevail: "worldly r \<longrightarrow> separates r \<longrightarrow> overcomes r"
    and other: "otherVirtue r \<longrightarrow> helps r"
    and own: "ownVirtue r \<longrightarrow> joins r"
    and helpful: "helps r \<longrightarrow> \<not> separates r"
    and uniting: "joins r \<longrightarrow> \<not> separates r"
  shows "\<not> separates r \<and> (otherVirtue r \<longrightarrow> helps r) \<and> (ownVirtue r \<longrightarrow> joins r)"
using assms by auto

lemma an_unchanging_wisdom_reaching_every_place_can_be_called_mobile_without_translating_from_one_place_to_another:
  fixes wisdom act :: "'being"
    and early late :: "'stage"
    and reaches :: "'place \<Rightarrow> bool"
    and present :: "'place \<Rightarrow> 'stage \<Rightarrow> bool"
    and changes :: "'being \<Rightarrow> bool"
    and causes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes everywhere: "\<forall>p t. present p t"
    and reach: "\<forall>p. reaches p"
    and mover: "causes wisdom act"
    and motion: "changes act"
    and fixed: "\<not> changes wisdom"
  shows "(\<forall>p. reaches p \<and> present p early \<and> present p late) \<and> \<not> (\<exists>p. \<not> present p early \<and> present p late) \<and> wisdom \<noteq> act"
proof -
 note distinct = causing_an_act_does_not_make_the_cause_the_mutable_act[where spirit=wisdom and act=act and changes=changes and causes=causes, OF mover motion fixed]
 show ?thesis using everywhere reach distinct[THEN conjunct2] by blast
qed

lemma augustines_inseparability_argument_and_the_masters_identification_of_the_highest_gift_require_different_premises:
  fixes charity spirit :: "'gift"
    and person :: "'person"
    and abides separated :: "'person \<Rightarrow> bool"
    and greater :: "'gift \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes adherent: "abides person"
    and security: "\<forall>p. abides p \<longrightarrow> \<not> separated p"
    and loveMax: "\<forall>g. \<not> greater g charity"
    and spiritMax: "\<forall>g. \<not> greater g spirit"
    and comparison: "charity \<noteq> spirit \<longrightarrow> greater charity spirit \<or> greater spirit charity"
  shows "\<not> separated person \<and> charity = spirit"
proof -
 note identity = two_unsurpassed_gifts_are_identical_if_distinct_gifts_admit_strict_comparison[where charity=charity and spirit=spirit and greater=greater, OF loveMax spiritMax]
 show ?thesis using identity comparison security[rule_format, of person] adherent by blast
qed

lemma healing_from_pride_can_increase_participation_in_charity_while_god_remains_its_object:
  fixes first second :: "'stage"
    and charity god :: "'object"
    and freedom :: "'stage \<Rightarrow> nat"
    and fullness :: "'stage \<Rightarrow> 'object \<Rightarrow> nat"
  assumes healing: "freedom first < freedom second"
    and charitable: "\<forall>x y. freedom x < freedom y \<longrightarrow> fullness x charity < fullness y charity"
    and identification: "charity = god"
  shows "fullness first god < fullness second god \<and> first \<noteq> second"
using assms by auto

lemma the_johannine_test_of_birth_and_knowledge_uses_the_positive_and_negative_cases_of_fraternal_love:
  fixes loves knows born :: "'person \<Rightarrow> bool"
  assumes positive: "\<forall>p. loves p \<longrightarrow> born p \<and> knows p"
    and negative: "\<forall>p. \<not> loves p \<longrightarrow> \<not> knows p"
  shows "(\<forall>p. knows p \<longleftrightarrow> loves p) \<and> (\<forall>p. knows p \<longrightarrow> born p)"
using assms by auto

lemma growth_in_the_ability_and_exercise_of_love_follows_the_greater_reception_without_changing_the_personal_gift:
  fixes first second :: "'stage"
    and spirit :: "'gift"
    and gift :: "'stage \<Rightarrow> 'gift"
    and received capacity exercise :: "'stage \<Rightarrow> nat"
  assumes oneGift: "\<forall>s. gift s = spirit"
    and growth: "received first < received second"
    and ability: "\<forall>x y. received x < received y \<longrightarrow> capacity x < capacity y"
    and acting: "\<forall>x y. received x < received y \<longrightarrow> exercise x < exercise y"
  shows "(capacity first < capacity second \<and> exercise first < exercise second) \<and> gift first = gift second \<and> \<not> (\<forall>x y. gift x = gift y \<longrightarrow> received x = received y)"
proof -
 have different: "received first \<noteq> received second" using growth by simp
 note uneven = same_charity_unequally_received[where first=first and second=second and spirit=spirit and gift=gift and measure=received, OF oneGift different]
 show ?thesis using uneven ability[rule_format, of first second] acting[rule_format, of first second] growth by blast
qed

end
