theory Lombard_Missions_And_Guardians_Arguments
  imports Lombard_Bodies_And_Orders_Arguments
begin

lemma passing_a_command_down_the_orders_does_not_require_every_order_to_appear_to_humans:
  fixes high middle low :: "'rank"
    and transmits :: "'rank \<Rightarrow> 'rank \<Rightarrow> bool"
    and appears :: "'rank \<Rightarrow> bool"
  assumes first: "transmits high middle"
    and second: "transmits middle low"
    and externalMission: "appears low"
    and attendance: "\<not> appears high"
  shows "(\<exists>i j. transmits high i \<and> transmits i j \<and> appears j) \<and> \<not> appears high"
  using assms by metis

lemma more_people_than_guardians_force_two_distinct_people_to_share_a_guardian:
  fixes people elect guardians :: "nat"
    and assigned :: "nat \<Rightarrow> nat"
  assumes count: "guardians = elect"
    and population: "elect < people"
    and inRange: "\<forall>p. p < people \<longrightarrow> assigned p < guardians"
  shows "\<exists>p q. p < people \<and> q < people \<and> p \<noteq> q \<and> assigned p = assigned q"
proof (rule ccontr)
  assume noPair: "\<not> (\<exists>p q. p < people \<and> q < people \<and> p \<noteq> q \<and> assigned p = assigned q)"
  have injection: "inj_on assigned {..<people}" using noPair by (auto simp: inj_on_def)
  have imageRange: "assigned ` {..<people} \<subseteq> {..<guardians}" using inRange by auto
  have comparison: "card {..<people} \<le> card {..<guardians}"
    by (rule card_inj_on_le[OF injection imageRange], simp)
  have excess: "\<not> people \<le> guardians"
    by (rule number_of_people_exceeds_individual_guardian_slots[where people=people and elect=elect and guardians=guardians, OF count population])
  from comparison excess show False by simp
qed

lemma later_knowledge_of_fulfilment_can_coexist_with_earlier_knowledge_by_some_messengers:
  fixes herald lower :: "'angel"
    and knowsBefore knowsFulfilled :: "'angel \<Rightarrow> bool"
  assumes announcement: "knowsBefore herald"
    and notYet: "\<not> knowsBefore lower"
    and completion: "\<forall>a. knowsFulfilled a"
  shows "(\<exists>a. knowsBefore a \<and> knowsFulfilled a) \<and> (\<exists>a. \<not> knowsBefore a \<and> knowsFulfilled a)"
  using assms by metis

lemma more_meritorious_acts_need_not_increase_the_strength_of_charity:
  fixes earlyActs laterActs earlyCharity laterCharity :: "nat"
  assumes activity: "earlyActs < laterActs"
    and sameLove: "earlyCharity = laterCharity"
  shows "earlyActs < laterActs \<and> \<not> (earlyCharity < laterCharity)"
  using assms by linarith

lemma an_occasional_mission_does_not_confer_the_office_of_regular_messenger:
  fixes higher ordinary :: "'angel"
    and sent regular bearsName :: "'angel \<Rightarrow> bool"
  assumes mission: "sent higher"
    and rare: "\<not> regular higher"
    and commission: "regular ordinary"
    and designation: "\<forall>a. bearsName a \<longleftrightarrow> regular a"
  shows "bearsName ordinary \<and> (\<exists>a. sent a \<and> \<not> bearsName a)"
  using assms by metis

lemma knowing_all_blessedness_conferring_truths_does_not_exclude_learning_another_mystery:
  fixes mystery :: "'truth"
    and beatifying knownBefore knownAfter :: "'truth \<Rightarrow> bool"
  assumes vision: "\<forall>x. beatifying x \<longrightarrow> knownBefore x"
    and unrevealed: "\<not> knownBefore mystery"
    and disclosed: "knownAfter mystery"
  shows "\<not> beatifying mystery \<and> (\<exists>x. knownAfter x \<and> \<not> knownBefore x)"
  using assms by metis

lemma the_first_accounts_increasing_measure_can_coexist_with_continued_possession_of_beatitude:
  fixes initial :: nat
  shows "\<exists>(possesses :: nat \<Rightarrow> bool) (degree :: nat \<Rightarrow> nat).
    degree 0 = initial \<and> (\<forall>n. possesses n) \<and> (\<forall>n. degree n < degree (n + 1))"
  by (rule exI[where x="\<lambda>_. True"], rule exI[where x="\<lambda>n. initial + n"]) simp

lemma the_good_common_to_every_guardian_does_not_identify_the_angel_specially_assigned_to_one_person:
  fixes ward :: "'person"
    and guardian other :: "'angel"
    and good :: "'angel \<Rightarrow> bool"
    and desiresSalvation assigned exhorts :: "'angel \<Rightarrow> 'person \<Rightarrow> bool"
  assumes angels: "good guardian \<and> good other"
    and different: "guardian \<noteq> other"
    and common: "\<forall>a p. good a \<longrightarrow> desiresSalvation a p"
    and office: "assigned guardian ward"
    and oneGuardian: "\<forall>a. assigned a ward \<longrightarrow> a = guardian"
    and charge: "\<forall>a p. assigned a p \<longrightarrow> exhorts a p"
  shows "(desiresSalvation guardian ward \<and> exhorts guardian ward) \<and> (desiresSalvation other ward \<and> \<not> assigned other ward) \<and> \<not> (\<forall>a p. desiresSalvation a p \<longrightarrow> assigned a p)"
  using assms by metis

lemma continuous_contemplation_and_a_rare_external_mission_can_belong_to_one_and_the_same_spirit:
  fixes seraph :: "'spirit"
    and mission usual :: "'occasion"
    and high :: "'spirit \<Rightarrow> bool"
    and sent contemplates :: "'spirit \<Rightarrow> 'occasion \<Rightarrow> bool"
  assumes rankReading: "high seraph"
    and errand: "sent seraph mission"
    and ordinarily: "\<not> sent seraph usual"
    and attendance: "\<forall>t. contemplates seraph t"
  shows "(sent seraph mission \<and> contemplates seraph mission) \<and> (\<not> sent seraph usual \<and> contemplates seraph usual) \<and> mission \<noteq> usual \<and> \<not> (\<forall>a. high a \<longrightarrow> \<not> sent a mission)"
proof -
 have exception: "\<not> (\<forall>a. high a \<longrightarrow> \<not> sent a mission)"
  by (rule isaiahs_seraph_tests_the_rule_for_external_mission[where messenger=seraph and high=high and sent="\<lambda>a. sent a mission", OF errand rankReading])
 show ?thesis using exception errand ordinarily attendance by metis
qed

lemma a_name_taken_from_the_work_and_a_name_fixed_to_one_spirit_diverge_if_the_work_has_two_ministers:
  fixes firstSpirit otherSpirit :: "'spirit"
    and firstTask otherTask :: "'occasion"
    and heals namedByOffice fixedBearer :: "'spirit \<Rightarrow> 'occasion \<Rightarrow> bool"
  assumes different: "firstSpirit \<noteq> otherSpirit"
    and earlier: "heals firstSpirit firstTask"
    and later: "heals otherSpirit otherTask"
    and office: "\<forall>a t. heals a t \<longrightarrow> namedByOffice a t"
    and personal: "\<forall>a t. fixedBearer a t \<longrightarrow> a = firstSpirit"
    and properFirst: "fixedBearer firstSpirit firstTask"
  shows "(namedByOffice firstSpirit firstTask \<and> fixedBearer firstSpirit firstTask) \<and> (namedByOffice otherSpirit otherTask \<and> \<not> fixedBearer otherSpirit otherTask) \<and> \<not> (\<forall>a t. namedByOffice a t \<longrightarrow> fixedBearer a t)"
  using assms by metis

lemma the_psalmists_messenger_name_can_follow_the_occasion_while_the_spirit_and_its_rank_persist:
  fixes higher :: "'spirit"
    and mission ordinary :: "'occasion"
    and designatedOrder :: "'rank"
    and rankOf :: "'spirit \<Rightarrow> 'rank"
    and isSpirit :: "'spirit \<Rightarrow> bool"
    and sent messengerTitle :: "'spirit \<Rightarrow> 'occasion \<Rightarrow> bool"
  assumes nature: "isSpirit higher"
    and otherRank: "rankOf higher \<noteq> designatedOrder"
    and errand: "sent higher mission"
    and usual: "\<not> sent higher ordinary"
    and office: "\<forall>a t. messengerTitle a t \<longleftrightarrow> sent a t"
  shows "isSpirit higher \<and> (messengerTitle higher mission \<and> \<not> messengerTitle higher ordinary) \<and> \<not> (\<forall>a t. messengerTitle a t \<longrightarrow> rankOf a = designatedOrder)"
  using assms by metis

lemma the_creators_descent_answers_an_objection_of_dignity_without_settling_which_orders_are_sent:
  fixes creator :: "'being"
    and exalted descends dishonored :: "'being \<Rightarrow> bool"
  assumes highest: "exalted creator"
    and coming: "descends creator"
    and dignity: "\<not> dishonored creator"
  shows "(\<exists>x. exalted x \<and> descends x \<and> \<not> dishonored x) \<and> \<not> (\<forall>x. exalted x \<longrightarrow> descends x \<longrightarrow> dishonored x)"
  using assms by metis

lemma a_guardian_for_each_soul_from_birth_is_compatible_with_two_people_having_the_same_guardian:
  fixes people elect guardians :: "nat"
    and assigned birth :: "nat \<Rightarrow> nat"
    and guards :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes count: "guardians = elect"
    and population: "elect < people"
    and inRange: "\<forall>p. p < people \<longrightarrow> assigned p < guardians"
    and commission: "\<forall>p t. p < people \<longrightarrow> birth p \<le> t \<longrightarrow> guards (assigned p) p t"
  shows "(\<forall>p. p < people \<longrightarrow> guards (assigned p) p (birth p)) \<and> (\<exists>p q g. p < people \<and> q < people \<and> p \<noteq> q \<and> guards g p (birth p) \<and> guards g q (birth q))"
proof -
 note shared = more_people_than_guardians_force_two_distinct_people_to_share_a_guardian[where people=people and elect=elect and guardians=guardians and assigned=assigned, OF count population inRange]
 have own: "\<And>p. p < people \<Longrightarrow> guards (assigned p) p (birth p)" using commission by auto
 obtain p q where p: "p < people" and q: "q < people" and distinct: "p \<noteq> q" and same: "assigned p = assigned q" using shared by blast
 have other: "guards (assigned p) q (birth q)" using own[OF q] same by simp
 show ?thesis using own p q distinct other by blast
qed

lemma a_guardian_shared_across_the_whole_human_population_need_not_have_two_wards_alive_at_the_same_time:
  fixes people elect guardians :: "nat"
    and assigned birth :: "nat \<Rightarrow> nat"
    and alive :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes count: "guardians = elect"
    and population: "elect < people"
    and inRange: "\<forall>x. x < people \<longrightarrow> assigned x < guardians"
    and atBirth: "\<forall>x. x < people \<longrightarrow> alive x (birth x)"
    and simultaneous: "\<forall>x y t. alive x t \<longrightarrow> alive y t \<longrightarrow> assigned x = assigned y \<longrightarrow> x = y"
  shows "\<exists>x y. x < people \<and> y < people \<and> x \<noteq> y \<and> assigned x = assigned y \<and> birth x \<noteq> birth y \<and> \<not> (\<exists>t. alive x t \<and> alive y t)"
proof -
 obtain x y where xIn: "x < people" and yIn: "y < people" and apart: "x \<noteq> y" and same: "assigned x = assigned y"
  using more_people_than_guardians_force_two_distinct_people_to_share_a_guardian[where people=people and elect=elect and guardians=guardians and assigned=assigned, OF count population inRange] by blast
 have separate: "\<not> (\<exists>t. alive x t \<and> alive y t)" using apart same simultaneous by blast
 have births: "birth x \<noteq> birth y" using atBirth xIn yIn separate by metis
 show ?thesis using xIn yIn apart same separate births by blast
qed

lemma the_heralds_partial_advance_disclosure_and_the_other_angels_later_discovery_can_both_end_in_full_knowledge_of_the_event:
  fixes herald lower :: "'angel"
    and informed completeBefore completeAfter :: "'angel \<Rightarrow> bool"
  assumes announcement: "informed herald"
    and incomplete: "\<not> completeBefore herald"
    and unrevealed: "\<not> informed lower"
    and presupposes: "\<forall>a. completeBefore a \<longrightarrow> informed a"
    and manifest: "\<forall>a. completeAfter a"
  shows "(\<exists>a. informed a \<and> \<not> completeBefore a \<and> completeAfter a) \<and> (\<exists>a. \<not> informed a \<and> \<not> completeBefore a \<and> completeAfter a) \<and> herald \<noteq> lower \<and> \<not> (\<forall>a. completeAfter a \<longrightarrow> \<not> informed a)"
proof -
 note histories = later_knowledge_of_fulfilment_can_coexist_with_earlier_knowledge_by_some_messengers[where herald=herald and lower=lower and knowsBefore=informed and knowsFulfilled=completeAfter, OF announcement unrevealed manifest]
 have one: "\<exists>a. informed a \<and> \<not> completeBefore a \<and> completeAfter a" using announcement incomplete manifest by blast
 have two: "\<exists>a. \<not> informed a \<and> \<not> completeBefore a \<and> completeAfter a" using unrevealed presupposes manifest by blast
 show ?thesis using one two histories announcement unrevealed by blast
qed

lemma the_reported_growth_of_angelic_beatitude_can_stop_at_judgment_without_erasing_either_its_earlier_presence_or_its_increase:
  fixes initial lastStage :: "nat"
  shows "\<exists>(possesses :: nat \<Rightarrow> bool) (degree :: nat \<Rightarrow> nat). degree 0 = initial \<and> (\<forall>t. possesses t) \<and> (\<forall>t. t < lastStage \<longrightarrow> degree t < degree (t + 1)) \<and> (\<forall>t. lastStage \<le> t \<longrightarrow> degree t = degree lastStage)"
proof -
 obtain holds :: "nat \<Rightarrow> bool" and d :: "nat \<Rightarrow> nat" where start: "d 0 = initial" and always: "\<forall>t. holds t" and grows: "\<forall>t. d t < d (t+1)"
  using the_first_accounts_increasing_measure_can_coexist_with_continued_possession_of_beatitude[of initial] by blast
 let ?capped = "\<lambda>t. d (min t lastStage)"
 have initial: "?capped 0 = initial" using start by simp
 have early: "\<forall>t. t < lastStage \<longrightarrow> ?capped t < ?capped (t+1)" using grows by auto
 have later: "\<forall>t. lastStage \<le> t \<longrightarrow> ?capped t = ?capped lastStage" by simp
 show ?thesis by (rule exI[where x=holds], rule exI[where x="?capped"], intro conjI, fact+)
qed

lemma gregorys_recognition_of_a_father_known_by_his_deeds_requires_neither_a_previous_meeting_nor_knowledge_of_every_mystery:
  fixes father :: "'person"
    and mystery :: "'truth"
    and formerlyMet knewByDeeds recognizes :: "'person \<Rightarrow> bool"
    and beatifying knownBefore knownAfter :: "'truth \<Rightarrow> bool"
  assumes oldWitness: "knewByDeeds father"
    and neverMet: "\<not> formerlyMet father"
    and recognition: "\<forall>p. knewByDeeds p \<longrightarrow> recognizes p"
    and vision: "\<forall>x. beatifying x \<longrightarrow> knownBefore x"
    and unseen: "\<not> knownBefore mystery"
    and revealed: "knownAfter mystery"
  shows "(recognizes father \<and> \<not> formerlyMet father) \<and> \<not> (\<forall>p. recognizes p \<longrightarrow> formerlyMet p) \<and> \<not> beatifying mystery \<and> \<not> (\<forall>x. knownAfter x \<longrightarrow> knownBefore x)"
proof -
 note truths = knowing_all_blessedness_conferring_truths_does_not_exclude_learning_another_mystery[where mystery=mystery and beatifying=beatifying and knownBefore=knownBefore and knownAfter=knownAfter, OF vision unseen revealed]
 have known: "recognizes father" using oldWitness recognition by blast
 show ?thesis using known neverMet truths by blast
qed

lemma the_command_in_zechariah_establishes_a_second_angelic_agent_without_identifying_the_order_of_isaiahs_messenger:
  fixes sender envoy :: "'angel"
    and commissions :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
    and addressesYoungMan :: "'angel \<Rightarrow> bool"
  assumes command: "commissions sender envoy"
    and differentRoles: "\<forall>p. \<not> commissions p p"
    and task: "addressesYoungMan envoy"
  shows "(sender \<noteq> envoy \<and> (\<exists>p r. commissions p r \<and> addressesYoungMan r)) \<and> \<not> (\<forall>p r. commissions p r \<longrightarrow> p = r) \<and> (\<exists>inHighestOrder::'angel \<Rightarrow> bool. \<not> inHighestOrder sender \<and> \<not> inHighestOrder envoy)"
proof -
 have different: "sender \<noteq> envoy" using command differentRoles by blast
 have withoutRank: "\<exists>inHighestOrder. \<not> inHighestOrder sender \<and> \<not> inHighestOrder envoy"
   by (rule exI[where x="\<lambda>p. False"], simp)
 show ?thesis using different command task withoutRank by blast
qed

lemma a_messenger_with_a_determinate_location_can_remain_in_the_presence_of_the_uncircumscribed_one_at_each_place_of_service:
  fixes sent resting :: "'occasion"
    and whereAt :: "'occasion \<Rightarrow> 'place"
    and hereThere :: "'place \<Rightarrow> bool"
    and doesWork beholds :: "'occasion \<Rightarrow> bool"
  assumes move: "whereAt sent \<noteq> whereAt resting"
    and service: "doesWork sent"
    and ordinary: "\<not> doesWork resting"
    and uncircumscribed: "\<forall>p. hereThere p"
    and contemplation: "\<forall>t. hereThere (whereAt t) \<longrightarrow> beholds t"
  shows "(hereThere (whereAt sent) \<and> hereThere (whereAt resting)) \<and> (beholds sent \<and> beholds resting) \<and> \<not> (\<forall>t. doesWork t \<longrightarrow> \<not> beholds t) \<and> sent \<noteq> resting \<and> \<not> doesWork resting"
  using assms by metis

lemma the_ministering_spirits_of_hebrews_can_be_counted_by_participation_in_the_command_or_by_members_of_the_outwardly_sent_orders:
  fixes high middle low :: "'rank"
    and transmits :: "'rank \<Rightarrow> 'rank \<Rightarrow> bool"
    and appears belongsToLower serves :: "'rank \<Rightarrow> bool"
  assumes first: "transmits high middle"
    and second: "transmits middle low"
    and mission: "appears low"
    and attendance: "\<not> appears high"
    and lower: "belongsToLower low"
    and scope: "\<forall>r. belongsToLower r \<longrightarrow> appears r"
    and service: "\<forall>r. appears r \<longrightarrow> serves r"
    and conveys: "\<forall>p r. transmits p r \<longrightarrow> serves p"
  shows "(serves high \<and> serves middle \<and> serves low) \<and> (\<forall>r. belongsToLower r \<longrightarrow> serves r) \<and> (\<exists>i j. transmits high i \<and> transmits i j \<and> appears j) \<and> \<not> (\<forall>r. serves r \<longrightarrow> appears r) \<and> \<not> belongsToLower high \<and> belongsToLower low"
proof -
 note relay = passing_a_command_down_the_orders_does_not_require_every_order_to_appear_to_humans[where high=high and middle=middle and low=low and transmits=transmits and appears=appears, OF first second mission attendance]
 show ?thesis using first second mission attendance lower scope service conveys relay by blast
qed

lemma in_the_two_readings_of_isaiahs_seraph_the_name_can_derive_from_the_work_or_the_work_can_be_credited_to_a_higher_cause:
  fixes subordinate chief :: "'spirit"
    and burnsImmediately highRank namedFromBurning credited :: "'spirit \<Rightarrow> bool"
    and communicates :: "'spirit \<Rightarrow> 'spirit \<Rightarrow> bool"
  assumes fire: "burnsImmediately subordinate"
    and exterior: "\<not> burnsImmediately chief"
    and lower: "\<not> highRank subordinate"
    and higher: "highRank chief"
    and office: "\<forall>p. burnsImmediately p \<longrightarrow> namedFromBurning p"
    and teaching: "communicates chief subordinate"
    and hierarchy: "\<forall>p r. communicates p r \<longrightarrow> burnsImmediately r \<longrightarrow> credited p"
  shows "(namedFromBurning subordinate \<and> \<not> highRank subordinate) \<and> (credited chief \<and> \<not> burnsImmediately chief) \<and> chief \<noteq> subordinate \<and> \<not> (\<forall>p. namedFromBurning p \<longrightarrow> highRank p) \<and> \<not> (\<forall>p. credited p \<longrightarrow> burnsImmediately p)"
  using assms by metis

end
