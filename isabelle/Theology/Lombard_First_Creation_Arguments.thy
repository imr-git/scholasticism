theory Lombard_First_Creation_Arguments
  imports Lombard_Human_Intention_Arguments Creation_And_Angelic_Time
begin

lemma novelty_of_a_created_effect_does_not_require_a_new_will_in_its_maker:
  fixes earlier later :: "'time"
    and willAt :: "'time \<Rightarrow> 'will"
    and existsAt :: "'time \<Rightarrow> bool"
  assumes unchanged: "willAt earlier = willAt later"
    and notYet: "\<not> existsAt earlier"
    and created: "existsAt later"
  shows "\<not> (\<exists>present::'will \<Rightarrow> bool. \<forall>t. existsAt t \<longleftrightarrow> present (willAt t))"
  using assms by metis

lemma the_almighty_will_to_unite_soul_and_body_needs_no_earlier_efficient_cause:
  fixes will :: "'being"
    and embodiment :: "'work"
    and wills :: "'being \<Rightarrow> 'work \<Rightarrow> bool"
    and causes greater :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes choice: "wills will embodiment"
    and priority: "\<forall>a b. causes a b \<longrightarrow> greater a b"
    and supreme: "\<forall>a. \<not> greater a will"
  shows "wills will embodiment \<and> \<not> (\<exists>a. causes a will)"
proof (rule conjI)
  show "wills will embodiment" by (rule choice)
  show "\<not> (\<exists>a. causes a will)"
    by (rule a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle[where will=will and causes=causes and greater=greater, OF priority supreme])
qed

lemma a_union_of_unequal_natures_defeats_inequality_as_a_bar_to_all_union:
  fixes soul body :: "'nature"
    and unequal united :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes disparity: "unequal soul body"
    and embodiment: "united soul body"
  shows "\<not> (\<forall>a b. unequal a b \<longrightarrow> \<not> united a b)"
  using assms by metis

lemma the_first_created_wisdom_is_not_the_uncreated_divine_wisdom:
  fixes angelicWisdom divineWisdom :: "'being"
    and created :: "'being \<Rightarrow> bool"
  assumes testimony: "created angelicWisdom"
    and divinity: "\<not> created divineWisdom"
  shows "angelicWisdom \<noteq> divineWisdom"
  using assms by metis

lemma priority_in_dignity_need_not_be_priority_in_time:
  fixes angel matter :: "'being"
    and beginsAt :: "'being \<Rightarrow> nat"
    and nobler :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes rank: "nobler angel matter"
    and common: "beginsAt angel = beginsAt matter"
  shows "nobler angel matter \<and> \<not> (beginsAt angel < beginsAt matter)"
proof
  show "nobler angel matter" by (rule rank)
  show "\<not> beginsAt angel < beginsAt matter" using common by simp
qed

lemma form_in_one_respect_coexists_with_an_absence_of_form_in_another:
  fixes angel :: "'subject"
    and nature confirmation :: "'form"
    and hasForm :: "'subject \<Rightarrow> 'form \<Rightarrow> bool"
  assumes received: "hasForm angel nature"
    and notYet: "\<not> hasForm angel confirmation"
  shows "nature \<noteq> confirmation"
  using assms by metis

lemma a_change_in_a_solar_effect_is_no_universal_test_for_a_change_in_its_source:
  fixes before after :: "'time"
    and sourceHeat :: "'time \<Rightarrow> 'heat"
    and effect :: "'time \<Rightarrow> bool"
  assumes continuity: "sourceHeat before = sourceHeat after"
    and first: "\<not> effect before"
    and produced: "effect after"
  shows "before \<noteq> after \<and> \<not> (\<forall>a b. \<not> effect a \<longrightarrow> effect b \<longrightarrow> sourceHeat a \<noteq> sourceHeat b)"
  using assms by metis

lemma the_strict_temporal_reading_of_sirach_conflicts_with_genesis_when_both_name_the_first_creatures:
  fixes angel divineWisdom matter :: "'being"
    and created :: "'being \<Rightarrow> bool"
    and earlier :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes spirit: "created angel"
    and divinity: "\<not> created divineWisdom"
    and body: "created matter"
    and different: "matter \<noteq> angel"
    and genesis: "\<forall>x. created x \<longrightarrow> \<not> earlier x matter"
  shows "angel \<noteq> divineWisdom \<and> \<not> earlier angel matter \<and> \<not> (\<forall>x. created x \<longrightarrow> x \<noteq> angel \<longrightarrow> earlier angel x)"
proof -
 have differentWisdom: "angel \<noteq> divineWisdom"
  by (rule the_first_created_wisdom_is_not_the_uncreated_divine_wisdom[where angelicWisdom=angel and divineWisdom=divineWisdom and created=created, OF spirit divinity])
 show ?thesis using differentWisdom spirit body different genesis by blast
qed

lemma the_ages_proposed_by_readers_of_jerome_would_have_to_extend_beyond_the_cycles_of_the_world:
  fixes service worldBeginning :: "'stage"
    and prior :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
    and inWorldTime angelsServe :: "'stage \<Rightarrow> bool"
  assumes alleged: "prior service worldBeginning"
    and serviceThere: "angelsServe service"
    and firstCycle: "\<forall>t. inWorldTime t \<longrightarrow> \<not> prior t worldBeginning"
    and onset: "inWorldTime worldBeginning"
  shows "(angelsServe service \<and> \<not> inWorldTime service) \<and> service \<noteq> worldBeginning \<and> \<not> (\<forall>s. angelsServe s \<longrightarrow> inWorldTime s)"
  using assms by metis

lemma the_scriptural_synonymy_of_creating_and_making_preserves_the_narrower_proper_sense_of_creation:
  fixes work :: "'act"
    and proper broad :: "'context"
    and fromNothing fromMatter :: "'act \<Rightarrow> bool"
    and calledCreation :: "'context \<Rightarrow> 'act \<Rightarrow> bool"
  assumes formed: "fromMatter work"
    and substrate: "\<not> fromNothing work"
    and strictMeaning: "\<forall>x. calledCreation proper x \<longleftrightarrow> fromNothing x"
    and scripturalUsage: "\<forall>x. calledCreation broad x \<longleftrightarrow> (fromNothing x \<or> fromMatter x)"
  shows "(\<forall>x. calledCreation proper x \<longrightarrow> calledCreation broad x) \<and> (\<exists>x. calledCreation broad x \<and> \<not> calledCreation proper x) \<and> proper \<noteq> broad"
proof -
 note scope = making_has_wider_scope_than_creation[where work=work and from_nothing=fromNothing and from_matter=fromMatter, OF formed substrate]
 show ?thesis using scope strictMeaning scripturalUsage by blast
qed

lemma the_same_maker_gives_being_to_the_soul_without_a_substrate_and_forms_the_body_from_earth:
  fixes soul body :: "'work"
    and god :: "'maker"
    and maker :: "'work \<Rightarrow> 'maker"
    and fromNothing fromEarth :: "'work \<Rightarrow> bool"
  assumes origin: "fromNothing soul"
    and formed: "fromEarth body"
    and earth: "\<forall>x. fromEarth x \<longrightarrow> \<not> fromNothing x"
    and one: "maker soul = god"
    and other: "maker body = god"
  shows "(maker soul = maker body \<and> soul \<noteq> body) \<and> (\<exists>x. maker x = god \<and> fromNothing x) \<and> (\<exists>x. maker x = god \<and> fromEarth x \<and> \<not> fromNothing x)"
  using assms by metis

lemma an_angel_and_a_human_share_the_rational_end_while_only_the_human_whole_includes_a_body:
  fixes angel human :: "'creature"
    and rational spiritualPart whollySpiritual embodied orderedToBeatitude :: "'creature \<Rightarrow> bool"
  assumes angelic: "rational angel \<and> whollySpiritual angel"
    and humanity: "rational human \<and> spiritualPart human \<and> embodied human"
    and purity: "\<forall>x. whollySpiritual x \<longrightarrow> \<not> embodied x"
    and endRule: "\<forall>x. rational x \<longrightarrow> orderedToBeatitude x"
  shows "(orderedToBeatitude angel \<and> orderedToBeatitude human) \<and> (whollySpiritual angel \<and> \<not> whollySpiritual human) \<and> (spiritualPart human \<and> angel \<noteq> human)"
  using assms by metis

lemma the_proposed_crown_for_embodied_service_depends_on_the_service_and_does_not_follow_from_embodiment_alone:
  fixes faithful neglectful :: "'person"
    and embodied servesInBody eligibleByThisService :: "'person \<Rightarrow> bool"
  assumes bodies: "embodied faithful \<and> embodied neglectful"
    and service: "servesInBody faithful"
    and omission: "\<not> servesInBody neglectful"
    and merit: "\<forall>p. embodied p \<longrightarrow> servesInBody p \<longrightarrow> eligibleByThisService p"
    and ground: "\<forall>p. eligibleByThisService p \<longrightarrow> servesInBody p"
  shows "(eligibleByThisService faithful \<and> \<not> eligibleByThisService neglectful) \<and> \<not> (\<forall>p. embodied p \<longrightarrow> eligibleByThisService p)"
  using assms by metis

lemma the_rebel_and_the_faithful_angel_share_their_first_dwelling_while_only_one_is_reported_to_leave_it:
  fixes lucifer faithful :: "'angel"
    and first later :: "'time"
    and dwells :: "'angel \<Rightarrow> 'time \<Rightarrow> bool"
    and proud :: "'angel \<Rightarrow> bool"
  assumes common: "\<forall>p. dwells p first"
    and revolt: "proud lucifer"
    and perseverance: "\<not> proud faithful"
    and departure: "\<forall>p. proud p \<longrightarrow> \<not> dwells p later"
    and remains: "\<forall>p. \<not> proud p \<longrightarrow> dwells p later"
  shows "(dwells lucifer first \<and> dwells faithful first) \<and> (\<not> dwells lucifer later \<and> dwells faithful later) \<and> (lucifer \<noteq> faithful \<and> first \<noteq> later) \<and> \<not> (\<forall>p. dwells p first \<longrightarrow> dwells p later)"
  using assms by metis

lemma isaiahs_ascent_cannot_be_a_first_entry_into_the_heaven_already_possessed_but_can_name_a_desired_height:
  fixes empyrean divineHeight object :: "'end"
    and has seeks :: "'end \<Rightarrow> bool"
    and dwelling :: "bool"
  assumes original: "dwelling"
    and creation: "dwelling \<longrightarrow> has empyrean"
    and creature: "\<not> has divineHeight"
    and desire: "seeks object"
    and newEnd: "\<forall>x. seeks x \<longrightarrow> \<not> has x"
    and alternatives: "object = empyrean \<or> object = divineHeight"
  shows "(has empyrean \<and> \<not> seeks empyrean) \<and> (object = divineHeight \<and> seeks divineHeight \<and> \<not> has divineHeight) \<and> (divineHeight \<noteq> empyrean \<and> object \<noteq> empyrean)"
proof -
 have here: "has empyrean" using original creation by simp
 note different = lucifers_aspiration_is_not_return_to_his_place[where place=empyrean and equality=divineHeight and alreadyHas=has, OF here creature]
 show ?thesis using different here desire newEnd creature alternatives by metis
qed

lemma the_predicate_fiery_can_mark_the_glossators_appeal_to_splendor_without_committing_him_to_an_inference_from_heat:
  fixes heaven :: "'thing"
    and brightness heat :: "'quality"
    and groundsName :: "'quality \<Rightarrow> bool"
    and has :: "'thing \<Rightarrow> 'quality \<Rightarrow> bool"
    and calledFiery :: "'thing \<Rightarrow> bool"
  assumes light: "has heaven brightness"
    and reason: "groundsName brightness"
    and excluded: "\<not> groundsName heat"
    and usage: "\<forall>x q. has x q \<longrightarrow> groundsName q \<longrightarrow> calledFiery x"
  shows "(calledFiery heaven \<and> has heaven brightness \<and> brightness \<noteq> heat) \<and> (\<exists>test::'quality \<Rightarrow> bool. test brightness \<and> \<not> test heat \<and> (\<forall>q. test q \<longrightarrow> groundsName q \<longrightarrow> calledFiery heaven)) \<and> (\<exists>test::'quality \<Rightarrow> bool. test brightness \<and> test heat \<and> (\<forall>q. test q \<longrightarrow> groundsName q \<longrightarrow> calledFiery heaven))"
proof -
 have diff: "brightness \<noteq> heat" using reason excluded by auto
 have named: "calledFiery heaven" using usage light reason by blast
 have cool: "\<exists>test::'quality \<Rightarrow> bool. test brightness \<and> \<not> test heat \<and> (\<forall>q. test q \<longrightarrow> groundsName q \<longrightarrow> calledFiery heaven)"
  using diff named by (intro exI[of _ "\<lambda>q. q = brightness"]) auto
 have hot: "\<exists>test::'quality \<Rightarrow> bool. test brightness \<and> test heat \<and> (\<forall>q. test q \<longrightarrow> groundsName q \<longrightarrow> calledFiery heaven)"
  using named by (intro exI[of _ "\<lambda>q. True"]) auto
 show ?thesis using named light diff cool hot by blast
qed

lemma the_createdness_of_an_exemplar_distinct_from_the_creator_denies_its_independent_eternity_without_denying_exemplarity:
  fixes creator exemplar material :: "'being"
    and made uncreated model :: "'being \<Rightarrow> bool"
  assumes origin: "\<forall>x. x \<noteq> creator \<longrightarrow> made x"
    and meaning: "\<forall>x. uncreated x \<longrightarrow> \<not> made x"
    and distinct: "exemplar \<noteq> creator \<and> material \<noteq> creator"
    and role: "model exemplar"
  shows "(model exemplar \<and> made exemplar \<and> made material) \<and> (\<not> uncreated exemplar \<and> \<not> uncreated material) \<and> \<not> (\<forall>x. model x \<longrightarrow> uncreated x)"
proof -
  note one = genesis_excludes_a_second_uncreated_principle[where creator=creator and made=made and uncreated=uncreated, OF origin meaning]
  show ?thesis using one distinct origin role by blast
qed

lemma the_order_of_naming_heaven_and_earth_does_not_impose_the_builders_sequence_on_their_first_production:
  fixes heaven earth :: "'thing"
    and first :: "'time"
    and begins :: "'thing \<Rightarrow> 'time"
    and spokenBefore :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and earlier :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes creation: "begins heaven = first \<and> begins earth = first"
    and sequence: "spokenBefore heaven earth"
    and strict: "\<forall>t. \<not> earlier t t"
  shows "(begins heaven = begins earth \<and> spokenBefore heaven earth) \<and> \<not> (\<forall>x y. spokenBefore x y \<longrightarrow> earlier (begins x) (begins y))"
using assms by metis

lemma the_passive_reading_excludes_harm_to_the_giver_while_the_active_reading_concerns_harm_done_by_the_giver:
  fixes giver recipient :: "'person"
    and harms :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and diminished injured :: "bool"
  assumes distinct: "giver \<noteq> recipient"
    and loss: "diminished \<longrightarrow> harms recipient giver"
    and wound: "injured \<longrightarrow> harms giver recipient"
  shows "((\<forall>x. \<not> harms x giver) \<longrightarrow> \<not> diminished) \<and> ((\<forall>x. \<not> harms giver x) \<longrightarrow> \<not> injured) \<and> (\<exists>r::'person \<Rightarrow> 'person \<Rightarrow> bool. r recipient giver \<and> \<not> r giver recipient) \<and> (\<exists>r::'person \<Rightarrow> 'person \<Rightarrow> bool. r giver recipient \<and> \<not> r recipient giver)"
proof -
  have received_harm: "(\<forall>x. \<not> harms x giver) \<longrightarrow> \<not> diminished" using loss by blast
  have inflicted_harm: "(\<forall>x. \<not> harms giver x) \<longrightarrow> \<not> injured" using wound by blast
  have relation_one: "\<exists>r. r recipient giver \<and> \<not> r giver recipient" by (rule exI[of _ "\<lambda>x y. x = recipient \<and> y = giver"]) (use distinct in auto)
  have relation_two: "\<exists>r. r giver recipient \<and> \<not> r recipient giver" by (rule exI[of _ "\<lambda>x y. x = giver \<and> y = recipient"]) (use distinct in auto)
  show ?thesis using received_harm inflicted_harm relation_one relation_two by blast
qed

lemma the_beneficiary_of_both_services_can_be_the_human_between_the_world_and_the_creator:
  fixes god human :: "'being"
    and worldly worship :: "'service"
    and recipient :: "'service \<Rightarrow> 'being"
    and benefits :: "'service \<Rightarrow> 'being \<Rightarrow> bool"
  assumes directions: "recipient worldly = human \<and> recipient worship = god"
    and worldlyAid: "benefits worldly human"
    and devotion: "benefits worship human"
    and perfection: "\<not> benefits worship god"
  shows "(benefits worldly human \<and> benefits worship human \<and> worldly \<noteq> worship) \<and> \<not> (\<forall>s x. benefits s x \<longrightarrow> x = recipient s)"
using assms by metis

lemma enjoyment_of_the_highest_good_fellowship_with_angels_and_service_from_lower_things_are_distinct_senses_of_ours:
  fixes god human angel lower :: "'being"
    and enjoy fellowship serves calledOurs :: "'being \<Rightarrow> bool"
    and benefits owns :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes high: "enjoy god"
    and peer: "fellowship angel"
    and low: "serves lower"
    and different: "god \<noteq> human"
    and aid: "benefits angel human"
    and title: "owns god angel"
    and exclusive: "\<forall>a b x. owns a x \<longrightarrow> owns b x \<longrightarrow> a = b"
    and ministry: "\<forall>x. benefits x human \<longrightarrow> serves x"
    and usage: "\<forall>x. enjoy x \<or> fellowship x \<or> serves x \<longrightarrow> calledOurs x"
  shows "(calledOurs god \<and> calledOurs angel \<and> calledOurs lower) \<and> (fellowship angel \<and> serves angel \<and> \<not> owns human angel) \<and> \<not> (\<forall>x. calledOurs x \<longrightarrow> owns human x)"
proof -
  have rights: "benefits angel human \<and> \<not> owns human angel"
  proof (rule ministry_for_another_need_not_confer_dominion_on_the_beneficiary[where master=god and servant=human and thing=angel and benefits=benefits and owns=owns])
    show "god \<noteq> human" by (rule different)
    show "benefits angel human" by (rule aid)
    show "owns god angel" by (rule title)
    show "\<And>a b x. owns a x \<Longrightarrow> owns b x \<Longrightarrow> a = b" using exclusive by blast
  qed
  show ?thesis using rights high peer low ministry usage by blast
qed

lemma the_glory_promised_to_embodied_humans_does_not_require_abandonment_of_their_own_bodies:
  fixes creation glory :: "'stage"
    and bodyOf :: "'stage \<Rightarrow> 'body"
    and glorified fellowship :: "'stage \<Rightarrow> bool"
  assumes same: "bodyOf creation = bodyOf glory"
    and earthly: "\<not> glorified creation"
    and gift: "glorified glory"
    and promise: "\<forall>s. glorified s \<longrightarrow> fellowship s"
  shows "(creation \<noteq> glory \<and> bodyOf creation = bodyOf glory \<and> fellowship glory) \<and> \<not> (\<forall>t u. \<not> glorified t \<longrightarrow> glorified u \<longrightarrow> bodyOf t \<noteq> bodyOf u)"
using assms by metis

lemma the_same_rule_of_obedience_can_preserve_one_order_in_its_dwelling_and_raise_another_to_a_new_one:
  fixes angel human :: "'spirit"
    and aboveAtFirst obeys aboveAtEnd :: "'spirit \<Rightarrow> bool"
  assumes places: "aboveAtFirst angel \<and> \<not> aboveAtFirst human"
    and faithful: "obeys angel \<and> obeys human"
    and preserve: "\<forall>p. aboveAtFirst p \<longrightarrow> obeys p \<longrightarrow> aboveAtEnd p"
    and raiseUp: "\<forall>p. \<not> aboveAtFirst p \<longrightarrow> obeys p \<longrightarrow> aboveAtEnd p"
  shows "(aboveAtEnd angel \<and> aboveAtEnd human) \<and> (aboveAtFirst angel \<and> \<not> aboveAtFirst human) \<and> \<not> (\<forall>p. aboveAtEnd p \<longrightarrow> aboveAtFirst p)"
using assms by blast

lemma the_argument_from_disparity_removes_a_barrier_to_blessed_union_while_the_promise_supplies_its_positive_ground:
  fixes soul flesh god :: "'nature"
    and unequal joined promised :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes disparity: "unequal soul flesh"
    and union: "joined soul flesh"
    and promise: "promised soul god"
    and efficacy: "\<forall>x y. promised x y \<longrightarrow> joined x y"
  shows "(\<not> (\<forall>x y. unequal x y \<longrightarrow> \<not> joined x y)) \<and> joined soul god"
proof -
  note limit = a_union_of_unequal_natures_defeats_inequality_as_a_bar_to_all_union[where soul=soul and body=flesh and unequal=unequal and united=joined, OF disparity union]
  show ?thesis using limit promise efficacy by blast
qed

lemma the_two_divisions_of_creatures_yield_three_subjects_for_the_teaching_that_follows:
  fixes rational embodied angel human lower :: "'creature \<Rightarrow> bool"
  assumes scope: "\<forall>x. \<not> rational x \<longrightarrow> embodied x"
    and spirit: "\<forall>x. angel x \<longleftrightarrow> rational x \<and> \<not> embodied x"
    and animal: "\<forall>x. human x \<longleftrightarrow> rational x \<and> embodied x"
    and body: "\<forall>x. lower x \<longleftrightarrow> \<not> rational x \<and> embodied x"
  shows "(\<forall>x. angel x \<or> human x \<or> lower x) \<and> (\<forall>x. angel x \<longrightarrow> \<not> human x) \<and> (\<forall>x. lower x \<longrightarrow> \<not> angel x \<and> \<not> human x)"
using assms by blast

lemma a_new_work_without_bodily_motion_can_satisfy_the_causal_sense_of_making_without_satisfying_the_artisans_sense:
  fixes before after :: "'time"
    and willAt :: "'time \<Rightarrow> 'will"
    and existsAt :: "'time \<Rightarrow> bool"
    and causes moves artisanActs causalActs :: "bool"
  assumes unchanged: "willAt before = willAt after"
    and absent: "\<not> existsAt before"
    and newWork: "existsAt after"
    and maker: "causes"
    and calm: "\<not> moves"
    and bodily: "artisanActs \<longrightarrow> moves"
    and agency: "causes \<longrightarrow> causalActs"
  shows "(causalActs \<and> \<not> artisanActs) \<and> \<not> (\<exists>p::'will \<Rightarrow> bool. \<forall>t. existsAt t \<longleftrightarrow> p (willAt t))"
proof -
  note n = novelty_of_a_created_effect_does_not_require_a_new_will_in_its_maker[where earlier=before and later=after and willAt=willAt and existsAt=existsAt, OF unchanged absent newWork]
  show ?thesis using n maker calm bodily agency by blast
qed

lemma absence_of_need_in_the_creator_and_the_receipt_of_a_gift_by_the_creature_answer_different_questions_about_its_end:
  fixes human god :: "'being"
    and understands loves enjoys :: "'being \<Rightarrow> bool"
    and hasAlready gains :: "'perfection \<Rightarrow> bool"
    and benefits :: "'being \<Rightarrow> bool"
  assumes rational: "understands human"
    and love: "\<forall>x. understands x \<longrightarrow> loves x"
    and fruition: "\<forall>x. loves x \<longrightarrow> enjoys x"
    and fullness: "\<forall>p. hasAlready p"
    and gain: "\<forall>p. gains p \<longrightarrow> \<not> hasAlready p"
    and fruit: "\<forall>x. enjoys x \<longrightarrow> benefits x"
    and need: "benefits god \<longrightarrow> (\<exists>p. gains p)"
  shows "(benefits human \<and> \<not> benefits god) \<and> human \<noteq> god"
proof -
  note p = worship_benefits_the_creature_without_perfecting_god[where human=human and understands=understands and loves=loves and enjoys=enjoys and hasAlready=hasAlready and gains=gains, OF rational love fruition fullness gain]
  show ?thesis using p fruit need by blast
qed

lemma a_world_present_at_the_first_time_cannot_have_a_strictly_earlier_world_at_every_time_of_its_existence:
  fixes first :: "'time"
    and worldAt :: "'time \<Rightarrow> bool"
    and earlier :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and eternalCreator :: "bool"
  assumes beginning: "worldAt first"
    and firstTime: "\<forall>t. \<not> earlier t first"
    and eternal: "eternalCreator"
  shows "eternalCreator \<and> \<not> (\<exists>t. earlier t first) \<and> \<not> (\<forall>t. worldAt t \<longrightarrow> (\<exists>s. earlier s t \<and> worldAt s))"
using assms by blast

lemma a_shared_intelligible_good_can_be_possessed_with_unequal_fullness_by_two_rational_creatures:
  fixes first second :: "'subject"
    and highest :: "'good"
    and object :: "'subject \<Rightarrow> 'good"
    and understanding possession :: "'subject \<Rightarrow> nat"
  assumes common: "object first = highest \<and> object second = highest"
    and growth: "understanding first < understanding second"
    and measure: "\<forall>x y. object x = object y \<longrightarrow> understanding x < understanding y \<longrightarrow> possession x < possession y"
  shows "(object first = object second \<and> possession first < possession second) \<and> \<not> (\<forall>x y. object x = object y \<longrightarrow> possession x = possession y)"
proof -
  have same: "object first = object second" using common by simp
  have more: "possession first < possession second" using measure same growth by blast
  have unequal: "possession first \<noteq> possession second" using more by simp
  show ?thesis using same more unequal by blast
qed

lemma the_son_and_the_common_divine_wisdom_are_excluded_from_created_wisdom_on_a_ground_distinct_from_begetting:
  fixes createdUse sonUse commonUse :: "'sense"
    and made begotten proceeds :: "'sense \<Rightarrow> bool"
  assumes creature: "made createdUse"
    and personal: "\<not> made sonUse \<and> begotten sonUse"
    and essential: "\<not> made commonUse \<and> \<not> begotten commonUse \<and> \<not> proceeds commonUse"
  shows "(createdUse \<noteq> sonUse \<and> createdUse \<noteq> commonUse) \<and> (sonUse \<noteq> commonUse \<and> \<not> proceeds commonUse)"
proof -
  have one: "createdUse \<noteq> sonUse" by (rule the_first_created_wisdom_is_not_the_uncreated_divine_wisdom[where created=made]) (use creature personal in auto)
  have two: "createdUse \<noteq> commonUse" by (rule the_first_created_wisdom_is_not_the_uncreated_divine_wisdom[where created=made]) (use creature essential in auto)
  show ?thesis using one two essential personal by auto
qed

lemma one_creator_of_all_things_and_a_common_first_instant_of_angel_and_matter_have_distinct_evidential_requirements:
  fixes angel matter :: "'creature"
    and created :: "'creature \<Rightarrow> bool"
    and beginsTogether beginsApart :: "'creature \<Rightarrow> nat"
  assumes allCreated: "\<forall>x. created x"
    and same: "beginsTogether angel = beginsTogether matter"
    and different: "beginsApart angel \<noteq> beginsApart matter"
  shows "(created angel \<and> created matter) \<and> (beginsTogether angel = beginsTogether matter \<and> beginsApart angel \<noteq> beginsApart matter) \<and> \<not> (\<forall>dates::'creature \<Rightarrow> nat. (\<forall>x. created x) \<longrightarrow> dates angel = dates matter)"
proof -
  have counter: "\<not> (\<forall>dates. (\<forall>x. created x) \<longrightarrow> dates angel = (dates matter::nat))" using allCreated different by blast
  show ?thesis using allCreated same different counter by blast
qed

lemma nothing_earlier_than_the_angel_does_not_mean_that_every_other_creature_is_later:
  fixes angel matter :: "'being"
    and begins :: "'being \<Rightarrow> nat"
    and nobler :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes dignity: "nobler angel matter"
    and common: "begins angel = begins matter"
    and first: "\<forall>x. \<not> begins x < begins angel"
    and distinct: "matter \<noteq> angel"
  shows "(nobler angel matter \<and> (\<forall>x. \<not> begins x < begins angel)) \<and> \<not> (\<forall>x. x \<noteq> angel \<longrightarrow> begins angel < begins x)"
proof -
  note limited = priority_in_dignity_need_not_be_priority_in_time[where angel=angel and matter=matter and beginsAt=begins and nobler=nobler, OF dignity common]
  show ?thesis using limited first distinct by blast
qed

lemma lordship_over_time_at_its_beginning_does_not_date_lordship_over_the_man_who_begins_later:
  fixes first later :: "'time"
    and earlier :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and lordOfTime humanExists lordOfHuman :: "'time \<Rightarrow> bool"
  assumes noEarlier: "\<forall>t. \<not> earlier t first"
    and origin: "lordOfTime first"
    and absent: "\<not> humanExists first"
    and related: "\<forall>t. lordOfHuman t \<longrightarrow> humanExists t"
    and laterRule: "lordOfHuman later"
  shows "(lordOfTime first \<and> \<not> (\<exists>t. earlier t first \<and> \<not> lordOfTime t)) \<and> (\<not> lordOfHuman first \<and> lordOfHuman later \<and> first \<noteq> later)"
proof -
  have earliest: "lordOfTime first \<and> \<not> (\<exists>t. earlier t first \<and> \<not> lordOfTime t)"
    by (rule being_lord_when_time_begins_entails_no_preceding_time_without_lordship[where first=first and angel=first and matter=first and earlier=earlier and lord_of_time=lordOfTime]) (use noEarlier origin in auto)
  show ?thesis using earliest absent related laterRule by metis
qed

lemma the_capacity_of_a_spirit_for_life_apart_from_conversion_does_not_by_itself_date_its_actual_conversion:
  fixes immediate delayed :: "'reading"
    and turns perfected :: "'reading \<Rightarrow> bool"
  assumes condition: "\<forall>r. perfected r \<longrightarrow> turns r"
    and atOnce: "turns immediate \<and> perfected immediate"
    and waiting: "\<not> turns delayed"
  shows "(perfected immediate \<and> \<not> perfected delayed) \<and> \<not> (\<forall>r. \<not> turns r)"
using assms by blast

lemma the_morning_stars_and_sons_in_jobs_address_supply_one_company_of_witnesses_on_bedes_interpretation:
  fixes foundation :: "'time"
    and star son angel :: "'being \<Rightarrow> bool"
    and praises existsAt :: "'being \<Rightarrow> 'time \<Rightarrow> bool"
  assumes song: "\<exists>x. star x \<and> praises x foundation"
    and gloss: "\<forall>x. star x \<longleftrightarrow> angel x"
    and sons: "\<forall>x. son x \<longleftrightarrow> angel x"
    and living: "\<forall>x t. praises x t \<longrightarrow> existsAt x t"
  shows "(\<exists>x. angel x \<and> existsAt x foundation) \<and> (\<exists>x. star x \<and> son x \<and> praises x foundation) \<and> \<not> (\<forall>x. star x \<longrightarrow> \<not> son x)"
proof -
  have witness: "\<exists>x. angel x \<and> existsAt x foundation"
    by (rule the_praise_in_job_requires_an_angelic_witness_at_the_foundation[where foundation=foundation and morning_star=star and angel=angel and praises=praises and exists_at=existsAt]) (use song gloss living in auto)
  show ?thesis using witness song gloss sons by blast
qed

lemma the_first_conditions_of_matter_and_spirit_exclude_different_subsequent_forms_under_the_same_comparison:
  fixes world angel :: "'subject"
    and confusion order nature conversion :: "'form"
    and hasForm :: "'subject \<Rightarrow> 'form \<Rightarrow> bool"
  assumes mixture: "hasForm world confusion"
    and undivided: "\<not> hasForm world order"
    and alive: "hasForm angel nature"
    and waiting: "\<not> hasForm angel conversion"
  shows "(confusion \<noteq> order \<and> nature \<noteq> conversion) \<and> (\<not> (\<forall>f. \<not> hasForm world f) \<and> \<not> (\<forall>f. \<not> hasForm angel f))"
proof -
  have physical: "confusion \<noteq> order" by (rule form_in_one_respect_coexists_with_an_absence_of_form_in_another[where angel=world and hasForm=hasForm, OF mixture undivided])
  have spiritual: "nature \<noteq> conversion" by (rule form_in_one_respect_coexists_with_an_absence_of_form_in_another[where angel=angel and hasForm=hasForm, OF alive waiting])
  show ?thesis using physical spiritual mixture alive by blast
qed

lemma the_count_of_years_for_our_world_does_not_measure_the_service_that_jeromes_readers_put_outside_its_cycles:
  fixes short long :: "'reading"
    and worldYears assignedEarlierYears :: "'reading \<Rightarrow> nat"
  assumes fixed: "worldYears short = worldYears long"
    and bounds: "worldYears short < 6000"
    and different: "assignedEarlierYears short \<noteq> assignedEarlierYears long"
  shows "(worldYears long < 6000 \<and> worldYears short < 6000) \<and> \<not> (\<exists>f::nat \<Rightarrow> nat. \<forall>r. assignedEarlierYears r = f (worldYears r))"
using assms by metis

lemma augustines_reading_in_the_word_can_accompany_a_temporal_beginning_without_making_the_word_the_first_created_instant:
  fixes word world :: "'being"
    and made firstWork :: "'being \<Rightarrow> bool"
    and through :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes divine: "\<not> made word"
    and initial: "firstWork world"
    and work: "\<forall>x. firstWork x \<longrightarrow> made x"
    and source: "through world word"
  shows "(firstWork world \<and> through world word \<and> world \<noteq> word) \<and> \<not> (\<forall>x p. firstWork x \<longrightarrow> through x p \<longrightarrow> firstWork p)"
using assms by blast

lemma the_beginning_of_the_ages_with_creation_does_not_put_every_individual_creature_at_the_first_instant:
  fixes world person :: "'being"
    and first :: "nat"
    and begins :: "'being \<Rightarrow> nat"
    and created :: "'being \<Rightarrow> bool"
  assumes order: "created world \<and> begins world = first"
    and individual: "created person \<and> first < begins person"
    and boundary: "\<forall>x. created x \<longrightarrow> first \<le> begins x"
  shows "(\<forall>x. created x \<longrightarrow> \<not> begins x < first) \<and> (begins world \<noteq> begins person \<and> \<not> (\<forall>x. created x \<longrightarrow> begins x = first))"
proof -
  have different: "begins person \<noteq> first" using individual by auto
  have limits: "\<forall>x. created x \<longrightarrow> \<not> begins x < first" using boundary by (metis not_less)
  show ?thesis using order individual different limits by metis
qed

lemma the_two_descriptions_of_jeromes_words_leave_the_masters_preference_distinct_from_an_unqualified_verdict:
  fixes reportOnly endorsed :: "'reading"
    and reports assents prefersCommon :: "'reading \<Rightarrow> bool"
  assumes words: "reports reportOnly \<and> reports endorsed"
    and preference: "prefersCommon reportOnly \<and> prefersCommon endorsed"
    and otherReading: "\<not> assents reportOnly \<and> assents endorsed"
  shows "(\<exists>r. reports r \<and> prefersCommon r \<and> \<not> assents r) \<and> (\<exists>r. reports r \<and> prefersCommon r \<and> assents r) \<and> \<not> (\<forall>r. reports r \<and> prefersCommon r \<longrightarrow> \<not> assents r)"
using assms by blast

lemma the_common_initial_habitation_requires_testimony_about_all_the_angels_in_addition_to_the_one_fall:
  fixes fallen faithful :: "'angel"
    and angel falls fills resident :: "'angel \<Rightarrow> bool"
  assumes rebel: "angel fallen \<and> falls fallen"
    and loyal: "angel faithful \<and> \<not> falls faithful"
    and fall: "\<forall>a. falls a \<longrightarrow> resident a"
    and company: "\<forall>a. angel a \<longrightarrow> fills a"
    and dwelling: "\<forall>a. fills a \<longrightarrow> resident a"
  shows "(resident fallen \<and> resident faithful \<and> (\<forall>a. angel a \<longrightarrow> resident a)) \<and> \<not> (\<forall>a. resident a \<longrightarrow> falls a)"
using assms by blast

end
