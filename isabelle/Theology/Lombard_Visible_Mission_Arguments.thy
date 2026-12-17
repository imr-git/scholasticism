theory Lombard_Visible_Mission_Arguments
  imports Lombard_Spirit_And_Origin_Arguments
begin

lemma cooperation_in_forming_the_humanity_entails_cooperation_in_this_sending:
  fixes spirit son :: "'person"
    and formsHumanity sendsSon :: "'person \<Rightarrow> bool"
  assumes spiritWorks: "formsHumanity spirit"
    and sonWorks: "formsHumanity son"
    and mission: "\<forall>p. formsHumanity p \<longrightarrow> sendsSon p"
  shows "sendsSon spirit \<and> sendsSon son"
  using assms by metis

lemma the_servant_form_does_not_supply_the_divine_agency_of_the_assumption:
  fixes divine human :: "'respect"
    and effectsAssumption :: "'respect \<Rightarrow> bool"
  assumes asGod: "effectsAssumption divine"
    and asMan: "\<not> effectsAssumption human"
  shows "divine \<noteq> human"
  using assms by metis

lemma being_made_known_is_insufficient_to_call_the_father_sent:
  fixes father :: "'person"
    and known fromAnother sent :: "'person \<Rightarrow> bool"
  assumes manifest: "known father"
    and underived: "\<not> fromAnother father"
    and origin: "\<forall>p. sent p \<longrightarrow> fromAnother p"
  shows "\<exists>p. known p \<and> \<not> sent p"
  using assms by metis

lemma a_mission_can_manifest_origin_without_inferior_nature:
  fixes father son :: "'person"
    and sends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes mission: "sends father son"
    and one: "nature father = nature son"
  shows "\<not> (\<forall>a b. sends a b \<longrightarrow> nature a \<noteq> nature b)"
  using assms by metis

lemma a_strict_comparison_of_the_son_with_himself_needs_distinct_respects:
  fixes divine human :: "'respect"
    and lower :: "'respect \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes comparison: "lower human divine"
    and strict: "\<forall>r. \<not> lower r r"
  shows "human \<noteq> divine"
  using assms by metis

lemma the_spirits_self_giving_follows_from_the_common_external_operation:
  fixes father son spirit :: "'person"
    and giving :: "'work"
    and performs :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and givenByWork :: "'work \<Rightarrow> 'person"
  assumes sharedAct: "performs father giving \<and> performs son giving"
    and common: "\<forall>w. performs father w \<longrightarrow> performs son w \<longrightarrow> performs spirit w"
    and recipient: "givenByWork giving = spirit"
  shows "\<exists>w. performs spirit w \<and> givenByWork w = spirit"
  using assms by metis

lemma an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place:
  fixes destination :: "'place"
    and alreadyPresent newlyArrives :: "'place \<Rightarrow> bool"
  assumes ubiquity: "\<forall>q. alreadyPresent q"
    and arrival: "\<forall>q. newlyArrives q \<longrightarrow> \<not> alreadyPresent q"
  shows "\<not> newlyArrives destination"
  using assms by metis

lemma the_fathers_authority_of_giving_the_sons_equal_glory_does_not_entail_inferiority_in_glory:
  fixes father son :: "'person"
    and glory :: "'person \<Rightarrow> 'glory"
    and givesTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and lessInGlory :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "givesTo father son"
    and equality: "glory son = glory father"
    and inferiority: "\<forall>p q. lessInGlory p q \<longrightarrow> glory p \<noteq> glory q"
  shows "\<not> lessInGlory son father \<and> \<not> (\<forall>p q. givesTo p q \<longrightarrow> lessInGlory q p)"
  using assms by metis

lemma excluding_the_spirit_from_the_power_to_give_the_personal_gift_would_break_equality_of_power:
  fixes father spirit :: "'person"
    and personalGift :: "'gift"
    and canGive :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
    and givenPerson :: "'gift \<Rightarrow> 'person"
  assumes giver: "canGive father personalGift"
    and commonPower: "\<forall>g. canGive father g \<longrightarrow> canGive spirit g"
    and identity: "givenPerson personalGift = spirit"
  shows "(\<exists>g. canGive spirit g \<and> givenPerson g = spirit) \<and> \<not> (canGive father personalGift \<and> \<not> canGive spirit personalGift)"
  using assms by metis

lemma the_doves_or_tongues_temporal_arrival_can_signify_inward_gift_without_spatial_arrival_of_the_spirit:
  fixes destination :: "'place"
    and appearance :: "'sign"
    and movesTo signifiesInwardGift :: "'sign \<Rightarrow> 'place \<Rightarrow> bool"
    and present arrives :: "'place \<Rightarrow> bool"
  assumes motion: "movesTo appearance destination"
    and sign: "signifiesInwardGift appearance destination"
    and ubiquity: "\<forall>p. present p"
    and localMotion: "\<forall>p. arrives p \<longrightarrow> \<not> present p"
  shows "(movesTo appearance destination \<and> signifiesInwardGift appearance destination) \<and> \<not> arrives destination"
proof -
 have noTravel: "\<not> arrives destination"
  by (rule an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place[where destination=destination and alreadyPresent=present and newlyArrives=arrives, OF ubiquity localMotion])
 show ?thesis using motion sign noTravel by blast
qed

lemma the_trinitys_giving_of_the_son_makes_him_an_agent_of_the_same_gift_he_is:
  fixes son :: "'person"
    and gift :: "'work"
    and divine :: "'person \<Rightarrow> bool"
    and outward :: "'work \<Rightarrow> bool"
    and acts :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and personGiven :: "'work \<Rightarrow> 'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes deity: "divine son"
    and mission: "outward gift"
    and shared: "\<forall>p w. divine p \<longrightarrow> outward w \<longrightarrow> acts p w"
    and origin: "\<forall>p. \<not> begets p p"
    and prophecy: "personGiven gift = son"
  shows "(\<exists>w. acts son w \<and> personGiven w = son) \<and> \<not> begets son son"
proof -
  have role: "acts son gift \<and> \<not> begets son son"
    by (rule son_cooperates_in_his_own_mission[where son=son and mission=gift and divine=divine and externalWork=outward and acts=acts and begets=begets, OF deity mission shared origin])
  show ?thesis using role prophecy by blast
qed

lemma the_spirits_temporal_giving_of_himself_cannot_be_taken_for_an_eternal_procession_from_himself:
  fixes father son spirit :: "'person"
    and gift :: "'work"
    and performs :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and givenByWork :: "'work \<Rightarrow> 'person"
    and proceedsFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes sharedAct: "performs father gift \<and> performs son gift"
    and common: "\<forall>w. performs father w \<longrightarrow> performs son w \<longrightarrow> performs spirit w"
    and recipient: "givenByWork gift = spirit"
    and source: "proceedsFrom spirit father \<and> proceedsFrom spirit son"
    and noSelf: "\<not> proceedsFrom spirit spirit"
  shows "(\<exists>w. performs spirit w \<and> givenByWork w = spirit) \<and> (proceedsFrom spirit father \<and> proceedsFrom spirit son \<and> \<not> proceedsFrom spirit spirit) \<and> \<not> (\<forall>w. performs spirit w \<longrightarrow> proceedsFrom (givenByWork w) spirit)"
proof -
 note selfGift = the_spirits_self_giving_follows_from_the_common_external_operation[where father=father and son=son and spirit=spirit and giving=gift and performs=performs and givenByWork=givenByWork, OF sharedAct common recipient]
 show ?thesis using selfGift source noSelf by blast
qed

lemma the_language_of_appearance_in_acts_leaves_open_a_question_that_lukes_bodily_description_of_the_dove_settles:
  fixes outward inward :: "'reading"
    and dove fire :: "'sign"
    and seen byEyes :: "'reading \<Rightarrow> 'sign \<Rightarrow> bool"
  assumes commonDove: "byEyes outward dove \<and> byEyes inward dove"
    and commonFire: "seen outward fire \<and> seen inward fire"
    and bodily: "byEyes outward fire"
    and spiritual: "\<not> byEyes inward fire"
  shows "(\<forall>s. s = dove \<longrightarrow> byEyes outward s \<and> byEyes inward s) \<and> (seen outward fire \<and> seen inward fire) \<and> outward \<noteq> inward \<and> \<not> (\<forall>r. seen r fire \<longrightarrow> byEyes r fire)"
  using assms by metis

lemma the_rock_already_in_use_and_the_dove_produced_for_a_sign_have_different_origins_as_signs:
  fixes rock dove humanity :: "'form"
    and appears assumed permanent alreadyExisted signifies :: "'form \<Rightarrow> bool"
  assumes doveShown: "appears dove"
    and passes: "\<not> permanent dove"
    and union: "\<forall>f. assumed f \<longrightarrow> permanent f"
    and incarnation: "assumed humanity"
    and earlier: "alreadyExisted rock \<and> signifies rock"
    and forSign: "\<not> alreadyExisted dove \<and> signifies dove"
  shows "(signifies rock \<and> signifies dove \<and> rock \<noteq> dove) \<and> (\<exists>f. appears f \<and> \<not> assumed f) \<and> permanent humanity \<and> \<not> (\<forall>f. signifies f \<longrightarrow> alreadyExisted f)"
proof -
 note distinction = visible_spirit_sign_need_not_be_assumed[where dove=dove and humanity=humanity and appears=appears and assumed=assumed and permanent=permanent, OF doveShown passes union incarnation]
 show ?thesis using distinction earlier forSign by blast
qed

lemma having_the_word_in_a_saint_does_not_make_the_saint_the_word_in_the_way_the_assumed_man_is_the_word:
  fixes word saint assumedMan :: "'person"
    and hasWord :: "'person \<Rightarrow> bool"
  assumes participation: "hasWord saint"
    and distinct: "saint \<noteq> word"
    and incarnation: "assumedMan = word"
  shows "(hasWord saint \<and> saint \<noteq> assumedMan) \<and> assumedMan = word \<and> \<not> (\<forall>p. hasWord p \<longrightarrow> p = word)"
  using assms by metis

lemma a_transient_manifestation_does_not_imply_a_transformation_of_the_divine_nature_into_the_sign:
  fixes spirit signForm :: "'being"
    and mutable signifies :: "'being \<Rightarrow> bool"
    and turnsInto :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes unchanging: "\<not> mutable spirit"
    and created: "mutable signForm \<and> signifies signForm"
    and alteration: "\<forall>x y. turnsInto x y \<longrightarrow> mutable x"
  shows "(signifies signForm \<and> mutable signForm \<and> \<not> mutable spirit) \<and> spirit \<noteq> signForm \<and> \<not> turnsInto spirit signForm"
  using assms by metis

lemma augustines_two_readings_of_the_speaker_in_jeremiah_allow_the_son_to_be_present_everywhere:
  fixes speaker father son spirit :: "'person"
    and present :: "'person \<Rightarrow> 'place \<Rightarrow> bool"
  assumes alternatives: "speaker = son \<or> speaker = father"
    and jeremiah: "\<forall>q. present speaker q"
    and wordWithFather: "\<forall>q. present father q \<longrightarrow> present son q"
    and psalm: "\<forall>q. \<not> present spirit q \<longrightarrow> False"
  shows "(\<forall>q. present son q) \<and> (\<forall>q. present spirit q)"
  using assms by metis

lemma the_scriptural_sending_of_both_persons_and_the_two_senders_of_the_spirit_require_no_previous_local_absence:
  fixes speaker father son spirit :: "'person"
    and present :: "'person \<Rightarrow> 'place \<Rightarrow> bool"
    and world :: "'place"
    and sends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and comes :: "'person \<Rightarrow> 'place \<Rightarrow> bool"
    and entersPreviouslyEmpty :: "'person \<Rightarrow> 'place \<Rightarrow> bool"
  assumes alternatives: "speaker = son \<or> speaker = father"
    and jeremiah: "\<forall>q. present speaker q"
    and wordWithFather: "\<forall>q. present father q \<longrightarrow> present son q"
    and psalm: "\<forall>q. \<not> present spirit q \<longrightarrow> False"
    and different: "father \<noteq> son"
    and promiseFather: "sends father spirit"
    and promiseSon: "sends son spirit"
    and galatians: "sends father son"
    and john: "comes son world"
    and localEntry: "\<forall>p q. entersPreviouslyEmpty p q \<longrightarrow> \<not> present p q"
  shows "(comes son world \<and> sends father son) \<and> (\<exists>who. sends who son \<and> sends who spirit) \<and> (\<exists>x y. x \<noteq> y \<and> sends x spirit \<and> sends y spirit) \<and> (\<not> entersPreviouslyEmpty son world \<and> \<not> entersPreviouslyEmpty spirit world)"
proof -
 note both = augustines_two_readings_of_the_speaker_in_jeremiah_allow_the_son_to_be_present_everywhere[where speaker=speaker and father=father and son=son and spirit=spirit and present=present, OF alternatives jeremiah wordWithFather psalm]
 have s: "\<forall>q. present son q" and h: "\<forall>q. present spirit q" using both by auto
 note a = an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place[where destination=world and alreadyPresent="present son" and newlyArrives="entersPreviouslyEmpty son", OF s]
 note b = an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place[where destination=world and alreadyPresent="present spirit" and newlyArrives="entersPreviouslyEmpty spirit", OF h]
 show ?thesis using a b localEntry different promiseFather promiseSon galatians john by metis
qed

lemma the_sons_cooperation_in_his_own_mission_refutes_a_rule_that_every_sender_as_such_outranks_the_one_sent:
  fixes son :: "'person"
    and mission :: "'work"
    and divine :: "'person \<Rightarrow> bool"
    and externalWork :: "'work \<Rightarrow> bool"
    and acts :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and begets sends outranks :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes deity: "divine son"
    and manifestation: "externalWork mission"
    and common: "\<forall>p w. divine p \<longrightarrow> externalWork w \<longrightarrow> acts p w"
    and origin: "\<forall>p. \<not> begets p p"
    and temporalSender: "\<forall>p. acts p mission \<longrightarrow> sends p son"
    and strict: "\<forall>p. \<not> outranks p p"
  shows "(sends son son \<and> \<not> begets son son) \<and> \<not> (\<forall>p q. sends p q \<longrightarrow> outranks p q)"
proof -
 note act = son_cooperates_in_his_own_mission[where son=son and mission=mission and divine=divine and externalWork=externalWork and acts=acts and begets=begets, OF deity manifestation common origin]
 show ?thesis using act temporalSender strict by metis
qed

lemma the_spirits_unchanging_divinity_and_the_onset_of_his_being_given_have_different_temporal_conditions:
  fixes before after :: "'time"
    and isGod givenToAnyone :: "'time \<Rightarrow> bool"
  assumes eternity: "\<forall>t. isGod t"
    and earlier: "\<not> givenToAnyone before"
    and later: "givenToAnyone after"
  shows "before \<noteq> after \<and> (\<exists>t. isGod t \<and> \<not> givenToAnyone t) \<and> (\<exists>t. isGod t \<and> givenToAnyone t) \<and> \<not> (\<forall>t. isGod t \<longrightarrow> givenToAnyone t)"
using assms by auto

lemma giving_himself_in_the_common_temporal_work_does_not_make_the_spirit_the_eternal_source_of_himself:
  fixes father son spirit :: "'person"
    and donation :: "'work"
    and performs :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and personGiven :: "'work \<Rightarrow> 'person"
    and sourceOfSelf :: "'person \<Rightarrow> bool"
  assumes joint: "performs father donation \<and> performs son donation"
    and common: "\<forall>w. performs father w \<longrightarrow> performs son w \<longrightarrow> performs spirit w"
    and identity: "personGiven donation = spirit"
    and origin: "\<not> sourceOfSelf spirit"
  shows "(\<exists>w. performs spirit w \<and> personGiven w = spirit) \<and> \<not> sourceOfSelf spirit \<and> \<not> (\<forall>p w. performs p w \<longrightarrow> personGiven w = p \<longrightarrow> sourceOfSelf p)"
proof -
 note selfgift = the_spirits_self_giving_follows_from_the_common_external_operation[where father=father and son=son and spirit=spirit and performs=performs and givenByWork=personGiven, OF joint common identity]
 show ?thesis using selfgift origin by blast
qed

lemma the_spirits_agency_in_the_conception_is_a_further_reason_beside_the_literal_sending_clause_of_galatians:
  fixes father son spirit :: "'person"
    and forms sends namedInVerse :: "'person \<Rightarrow> bool"
  assumes formation: "forms father \<and> forms son \<and> forms spirit"
    and mission: "\<forall>p. forms p \<longrightarrow> sends p"
    and wording: "namedInVerse father \<and> \<not> namedInVerse spirit"
  shows "(sends father \<and> sends son \<and> sends spirit) \<and> (\<exists>p. sends p \<and> \<not> namedInVerse p) \<and> \<not> (\<forall>p. sends p \<longrightarrow> namedInVerse p)"
proof -
 note co = cooperation_in_forming_the_humanity_entails_cooperation_in_this_sending[where spirit=spirit and son=son and formsHumanity=forms and sendsSon=sends, OF formation[THEN conjunct2, THEN conjunct2] formation[THEN conjunct2, THEN conjunct1] mission]
 have paternal: "sends father" using mission[rule_format, of father] formation by blast
 show ?thesis using paternal co wording by blast
qed

lemma the_reciprocal_sending_of_spirit_and_son_excludes_a_strict_order_of_divine_power_among_all_senders:
  fixes son spirit :: "'person"
    and sends higher :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes isaiah: "sends spirit son"
    and promise: "sends son spirit"
    and asymmetry: "\<forall>a b. higher a b \<longrightarrow> \<not> higher b a"
  shows "(sends spirit son \<and> sends son spirit) \<and> \<not> (\<forall>a b. sends a b \<longrightarrow> higher a b)"
proof -
 have contrast: "higher spirit son \<longrightarrow> \<not> higher son spirit" using asymmetry[rule_format, of spirit son] by blast
 show ?thesis using isaiah promise contrast by blast
qed

lemma the_anointing_and_sending_in_luke_apply_to_the_son_as_man_while_the_spirit_is_in_him_as_god:
  fixes human divine :: "'respect"
    and anointed commissioned spiritAbove spiritIn :: "'respect \<Rightarrow> bool"
  assumes ministry: "anointed human \<and> commissioned human"
    and anointing: "\<forall>r. anointed r \<longrightarrow> spiritAbove r"
    and deity: "spiritIn divine \<and> \<not> spiritAbove divine"
  shows "human \<noteq> divine \<and> (spiritAbove human \<and> commissioned human) \<and> spiritIn divine \<and> \<not> (\<forall>r. spiritIn r \<longrightarrow> spiritAbove r)"
using assms by auto

lemma the_unnamed_giver_in_isaiah_and_the_self_giving_of_the_son_in_galatians_leave_no_divine_self_subjection:
  fixes son :: "'person"
    and named gives :: "'person \<Rightarrow> bool"
    and subjectTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes prophet: "\<not> named son"
    and galatians: "gives son"
    and strict: "\<forall>p. \<not> subjectTo p p"
  shows "(\<exists>p. gives p \<and> \<not> named p) \<and> \<not> subjectTo son son \<and> \<not> (\<forall>p. gives p \<longrightarrow> subjectTo son p)"
using assms by auto

lemma sanctification_and_handing_over_supply_two_independent_counterexamples_to_the_exclusion_of_self_and_other_agency:
  fixes father son :: "'person"
    and sanctifies handsOver :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes apart: "father \<noteq> son"
    and sanctification: "sanctifies father son \<and> sanctifies son son"
    and sacrifice: "handsOver father son \<and> handsOver son son"
  shows "(\<exists>x y. x \<noteq> y \<and> sanctifies x y \<and> sanctifies y y) \<and> (\<exists>x y. x \<noteq> y \<and> handsOver x y \<and> handsOver y y) \<and> \<not> (\<forall>x y. x \<noteq> y \<longrightarrow> sanctifies x y \<longrightarrow> \<not> sanctifies y y) \<and> \<not> (\<forall>x y. x \<noteq> y \<longrightarrow> handsOver x y \<longrightarrow> \<not> handsOver y y)"
using assms by auto

lemma assuming_a_visible_humanity_while_retaining_the_divine_form_does_not_convert_the_word_into_a_visible_creature:
  fixes father son :: "'person"
    and retainsDivinity changedIntoCreature visibleInHumanity effectsAssumption :: "'person \<Rightarrow> bool"
  assumes abiding: "retainsDivinity son"
    and createdAppearance: "visibleInHumanity son"
    and conversion: "\<forall>p. changedIntoCreature p \<longrightarrow> \<not> retainsDivinity p"
    and common: "\<forall>p. retainsDivinity p \<longrightarrow> effectsAssumption p"
    and fatherAlso: "effectsAssumption father"
  shows "(visibleInHumanity son \<and> \<not> changedIntoCreature son) \<and> (effectsAssumption father \<and> effectsAssumption son) \<and> \<not> (\<forall>p. visibleInHumanity p \<longrightarrow> \<not> effectsAssumption p)"
using assms by auto

lemma the_later_inward_mission_does_not_multiply_incarnations_or_make_the_eternal_birth_itself_temporal:
  fixes nativity later :: "'time"
    and incarnate inward sent :: "'time \<Rightarrow> bool"
    and eternalBirthOccursAt :: "'time \<Rightarrow> bool"
  assumes unique: "\<forall>t. incarnate t \<longrightarrow> t = nativity"
    and apart: "later \<noteq> nativity"
    and manifest: "inward later"
    and mission: "\<forall>t. inward t \<longrightarrow> sent t"
    and timeless: "\<forall>t. \<not> eternalBirthOccursAt t"
  shows "(\<exists>t. sent t \<and> \<not> incarnate t) \<and> (sent later \<and> \<not> eternalBirthOccursAt later) \<and> \<not> (\<forall>t. sent t \<longrightarrow> eternalBirthOccursAt t)"
proof -
 note other = repeated_mission_and_unique_incarnation[where nativity=nativity and later=later and incarnate=incarnate and knownInwardly=inward and sent=sent, OF unique apart manifest mission]
 have nowSent: "sent later" using mission[rule_format, OF manifest] .
 show ?thesis using other nowSent timeless[rule_format, of later] by blast
qed

lemma a_prophet_and_an_angel_can_participate_in_wisdom_without_the_word_becoming_either_recipient:
  fixes word prophet angel :: "'person"
    and dwellsWith :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and human angelic messenger :: "'person \<Rightarrow> bool"
  assumes visits: "dwellsWith word prophet \<and> dwellsWith word angel"
    and different: "word \<noteq> prophet \<and> word \<noteq> angel"
    and assumption: "human word \<and> \<not> angelic word"
    and office: "messenger word"
  shows "(dwellsWith word prophet \<and> word \<noteq> prophet) \<and> (dwellsWith word angel \<and> word \<noteq> angel) \<and> (messenger word \<and> human word \<and> \<not> angelic word) \<and> \<not> (\<forall>p. messenger p \<longrightarrow> angelic p)"
using assms by auto

lemma wisdom_becoming_sensibly_present_in_the_world_differs_from_a_living_minds_apprehension_of_the_eternal:
  fixes saint :: "'person"
    and bodilyHere contemplates inwardMission sensibleMission :: "'person \<Rightarrow> bool"
  assumes life: "bodilyHere saint"
    and knowledge: "contemplates saint"
    and mission: "\<forall>p. contemplates p \<longrightarrow> inwardMission p"
    and invisible: "\<forall>p. contemplates p \<longrightarrow> \<not> sensibleMission p"
  shows "(bodilyHere saint \<and> inwardMission saint \<and> \<not> sensibleMission saint) \<and> \<not> (\<forall>p. inwardMission p \<longrightarrow> sensibleMission p) \<and> \<not> (\<forall>p. contemplates p \<longrightarrow> \<not> bodilyHere p)"
using assms by auto

lemma a_hypothetical_visible_appearance_of_the_underived_father_would_still_leave_him_without_a_sender:
  fixes father son spirit :: "'person"
    and known fromAnother sent appears :: "'person \<Rightarrow> bool"
    and sends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes knowledge: "known father"
    and paternal: "\<not> fromAnother father"
    and condition: "\<forall>p. sent p \<longrightarrow> fromAnother p"
    and appearance: "appears father"
    and sender: "\<forall>p q. sends p q \<longrightarrow> sent q"
  shows "(\<exists>p. known p \<and> \<not> sent p) \<and> (appears father \<and> \<not> sends son father \<and> \<not> sends spirit father) \<and> \<not> (\<forall>p. appears p \<longrightarrow> sent p)"
proof -
 note witness = being_made_known_is_insufficient_to_call_the_father_sent[where father=father and known=known and fromAnother=fromAnother and sent=sent, OF knowledge paternal condition]
 have excluded: "\<not> sent father" using condition[rule_format, of father] paternal by blast
 show ?thesis using witness excluded appearance sender[rule_format, of son father] sender[rule_format, of spirit father] by blast
qed

lemma the_multiple_speakers_can_agree_on_who_is_sent_while_disagreeing_on_whether_mission_implies_inequality:
  fixes father son spirit :: "'person"
    and sends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes sources: "sends father son \<and> sends father spirit"
    and common: "nature father = nature son \<and> nature father = nature spirit"
    and paternal: "\<forall>p. \<not> sends p father"
  shows "\<not> (\<forall>p q. sends p q \<longrightarrow> nature p \<noteq> nature q) \<and> (\<not> sends son father \<and> \<not> sends spirit father) \<and> (sends father spirit \<and> nature father = nature spirit)"
proof -
 note exclusion = a_mission_can_manifest_origin_without_inferior_nature[where father=father and son=son and sends=sends and nature=nature, OF sources[THEN conjunct1] common[THEN conjunct1]]
 show ?thesis using exclusion paternal[rule_format, of son] paternal[rule_format, of spirit] sources common by blast
qed

lemma the_sons_denial_of_coming_from_himself_in_the_servant_form_does_not_cancel_his_divine_agency_in_the_assumption:
  fixes divine human :: "'respect"
    and effectsAssumption sentUnder :: "'respect \<Rightarrow> bool"
  assumes active: "effectsAssumption divine"
    and incarnate: "sentUnder human"
    and humanLimit: "\<not> effectsAssumption human"
  shows "divine \<noteq> human \<and> (\<exists>r. sentUnder r \<and> \<not> effectsAssumption r) \<and> \<not> (\<forall>r. \<not> effectsAssumption r)"
proof -
 note distinction = the_servant_form_does_not_supply_the_divine_agency_of_the_assumption[where divine=divine and human=human and effectsAssumption=effectsAssumption, OF active humanLimit]
 show ?thesis using distinction active incarnate humanLimit by blast
qed

lemma the_inward_mission_can_reach_a_soul_advancing_in_wisdom_as_well_as_a_perfected_one_according_to_capacity:
  fixes learner mature :: "'soul"
    and perceives sent perfected learns :: "'soul \<Rightarrow> bool"
  assumes first: "perceives learner \<and> \<not> perfected learner"
    and second: "perceives mature \<and> perfected mature"
    and mission: "\<forall>p. perceives p \<longrightarrow> sent p"
    and teaching: "learns learner"
  shows "(sent learner \<and> learns learner) \<and> (sent mature \<and> perfected mature) \<and> \<not> (\<forall>p. sent p \<longrightarrow> perfected p) \<and> learner \<noteq> mature"
using assms by auto

lemma an_outward_manifestation_can_signal_an_inward_giving_even_though_daily_inward_giving_does_not_require_a_visible_creature:
  fixes publicEvent ordinary :: "'occasion"
    and inward hasSign :: "'occasion \<Rightarrow> bool"
  assumes pentecost: "inward publicEvent \<and> hasSign publicEvent"
    and daily: "inward ordinary \<and> \<not> hasSign ordinary"
  shows "publicEvent \<noteq> ordinary \<and> (\<exists>t. inward t \<and> hasSign t) \<and> (\<exists>t. inward t \<and> \<not> hasSign t) \<and> \<not> (\<forall>t. inward t \<longrightarrow> hasSign t)"
using assms by auto

lemma a_creature_can_have_a_distinct_signifying_office_without_a_greater_degree_of_the_spirits_presence:
  fixes selected other :: "'creature"
    and presence :: "'creature \<Rightarrow> 'measure"
    and signals :: "'creature \<Rightarrow> bool"
  assumes equal: "presence selected = presence other"
    and office: "signals selected \<and> \<not> signals other"
  shows "selected \<noteq> other \<and> \<not> (\<exists>test::'measure \<Rightarrow> bool. \<forall>x. signals x \<longleftrightarrow> test (presence x))"
proof -
 have distinct: "selected \<noteq> other" using office by auto
 have impossible: "\<not> (\<exists>test. \<forall>x. signals x \<longleftrightarrow> test (presence x))"
 proof
  assume "\<exists>test. \<forall>x. signals x \<longleftrightarrow> test (presence x)"
  then obtain test where represents: "\<forall>x. signals x \<longleftrightarrow> test (presence x)" by blast
  show False using represents[rule_format, of selected] represents[rule_format, of other] equal office by simp
 qed
 show ?thesis using distinct impossible by blast
qed

lemma the_temporally_visible_creature_can_direct_the_observer_to_an_eternally_present_but_invisible_spirit:
  fixes creature spirit :: "'being"
    and visible temporal alwaysPresent :: "'being \<Rightarrow> bool"
    and pointsTo :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes sign: "visible creature \<and> temporal creature"
    and referent: "\<not> visible spirit \<and> alwaysPresent spirit"
    and teaching: "pointsTo creature spirit"
  shows "(\<exists>a b. visible a \<and> temporal a \<and> pointsTo a b \<and> \<not> visible b \<and> alwaysPresent b) \<and> creature \<noteq> spirit \<and> \<not> (\<forall>a b. visible a \<longrightarrow> pointsTo a b \<longrightarrow> visible b)"
using assms by auto

lemma the_conditional_about_a_greater_sender_applies_to_the_son_as_made_without_extending_to_the_son_through_whom_all_things_are_made:
  fixes human divine :: "'respect"
    and made lowerThanFather creator equalToFather :: "'respect \<Rightarrow> bool"
  assumes galatians: "made human"
    and asMade: "\<forall>r. made r \<longrightarrow> lowerThanFather r"
    and word: "creator divine \<and> equalToFather divine"
    and strict: "\<forall>r. equalToFather r \<longrightarrow> \<not> lowerThanFather r"
  shows "(made human \<and> lowerThanFather human) \<and> (creator divine \<and> \<not> lowerThanFather divine) \<and> human \<noteq> divine"
using assms by auto

lemma sharing_a_created_appearance_gives_no_common_ground_for_lower_predication_when_only_one_form_is_personally_assumed:
  fixes dove humanity :: "'form"
    and appears assumed permanent transfersMeasure :: "'form \<Rightarrow> bool"
  assumes visible: "appears dove"
    and passes: "\<not> permanent dove"
    and union: "\<forall>f. assumed f \<longrightarrow> permanent f"
    and incarnation: "assumed humanity"
    and ground: "\<forall>f. transfersMeasure f \<longleftrightarrow> assumed f"
  shows "(\<exists>f. appears f \<and> \<not> assumed f) \<and> (transfersMeasure humanity \<and> \<not> transfersMeasure dove) \<and> \<not> (\<forall>f. appears f \<longrightarrow> transfersMeasure f)"
proof -
 note cited = visible_spirit_sign_need_not_be_assumed[where dove=dove and humanity=humanity and appears=appears and assumed=assumed and permanent=permanent, OF visible passes union incarnation]
 have noMeasure: "\<not> transfersMeasure dove" using passes union[rule_format, of dove] ground[rule_format, of dove] by blast
 show ?thesis using cited[THEN conjunct1] ground[rule_format, of humanity] incarnation noMeasure visible by blast
qed

lemma flesh_predicated_of_the_word_names_the_whole_man_and_does_not_mean_only_the_words_indwelling_in_a_wise_person:
  fixes word saint assumedMan :: "'person"
    and hasWord isHuman :: "'person \<Rightarrow> bool"
  assumes participation: "hasWord saint"
    and distinct: "saint \<noteq> word"
    and incarnation: "assumedMan = word"
    and whole: "isHuman assumedMan"
  shows "isHuman word \<and> (hasWord saint \<and> saint \<noteq> assumedMan) \<and> \<not> (\<forall>p. hasWord p \<longrightarrow> p = word)"
proof -
 note comparison = having_the_word_in_a_saint_does_not_make_the_saint_the_word_in_the_way_the_assumed_man_is_the_word[where word=word and saint=saint and assumedMan=assumedMan and hasWord=hasWord, OF participation distinct incarnation]
 show ?thesis using comparison whole incarnation by blast
qed

lemma the_son_under_his_human_measure_can_be_lower_than_each_divine_person_without_dividing_the_common_divine_measure:
  fixes father son spirit :: "'person"
    and human :: "'respect"
    and asDivine :: "'person \<Rightarrow> 'respect"
    and below :: "'respect \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes one: "asDivine father = asDivine son \<and> asDivine son = asDivine spirit"
    and servant: "below human (asDivine son)"
    and strict: "\<forall>n. \<not> below n n"
  shows "(below human (asDivine father) \<and> below human (asDivine son) \<and> below human (asDivine spirit)) \<and> human \<noteq> asDivine son \<and> \<not> below (asDivine son) (asDivine son)"
proof -
 note distinguish = comparison_in_two_natures[where humanity=human and deity="asDivine son" and less=below, OF servant strict]
 show ?thesis using one servant distinguish by auto
qed

lemma the_letter_to_maximus_distinguishes_under_the_angels_from_subjection_to_human_parents_and_from_equal_divinity:
  fixes christ parent angel :: "'person"
    and humanlyBelow :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and equalDivineToFather :: "'person \<Rightarrow> bool"
    and obeys :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes angels: "humanlyBelow christ angel"
    and family: "obeys christ parent"
    and obedience: "\<forall>p q. obeys p q \<longrightarrow> humanlyBelow p q"
    and divine: "equalDivineToFather christ"
  shows "(humanlyBelow christ angel \<and> humanlyBelow christ parent) \<and> equalDivineToFather christ \<and> \<not> (\<forall>p q. humanlyBelow p q \<longrightarrow> \<not> equalDivineToFather p)"
using assms by auto

lemma the_son_who_images_the_unbegotten_father_by_birth_does_not_thereby_receive_the_fathers_underived_mode_of_origin:
  fixes father son :: "'person"
    and glory :: "'person \<Rightarrow> 'glory"
    and gives lower imageOf fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes gift: "gives father son"
    and equality: "glory son = glory father"
    and inferiority: "\<forall>p q. lower p q \<longrightarrow> glory p \<noteq> glory q"
    and likeness: "imageOf son father"
    and birth: "fromPerson son father"
    and underived: "\<forall>q. \<not> fromPerson father q"
  shows "(imageOf son father \<and> \<not> lower son father) \<and> (fromPerson son father \<and> \<not> fromPerson father father) \<and> \<not> (\<forall>p. imageOf p father \<longrightarrow> (\<forall>q. \<not> fromPerson p q))"
proof -
 note equalityResult = the_fathers_authority_of_giving_the_sons_equal_glory_does_not_entail_inferiority_in_glory[where father=father and son=son and glory=glory and givesTo=gives and lessInGlory=lower, OF gift equality inferiority]
 show ?thesis using equalityResult[THEN conjunct1] likeness birth underived[rule_format, of father] by blast
qed

lemma hilarys_restoration_of_glory_according_to_the_flesh_is_distinct_from_the_equal_glory_the_son_receives_by_nativity:
  fixes divine human :: "'respect"
    and before after :: "'time"
    and glorious :: "'respect \<Rightarrow> 'time \<Rightarrow> bool"
  assumes birth: "\<forall>t. glorious divine t"
    and condition: "\<not> glorious human before"
    and restoration: "glorious human after"
  shows "(glorious divine before \<and> glorious divine after) \<and> (\<not> glorious human before \<and> glorious human after) \<and> divine \<noteq> human \<and> before \<noteq> after"
using assms by auto

end
