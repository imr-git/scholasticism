theory Lombard_Simplicity_Arguments
  imports Lombard_Personal_Power_Arguments
begin

lemma eternal_existence_excludes_an_earlier_or_later_absence:
  fixes past present future :: "'time"
    and existsAt :: "'time \<Rightarrow> bool"
  assumes always: "\<forall>t. existsAt t"
  shows "(existsAt past \<and> existsAt present \<and> existsAt future) \<and> \<not> (\<exists>t. \<not> existsAt t)"
  using assms by metis

lemma an_immortal_soul_in_one_sense_can_still_change_in_affection:
  fixes soul :: "'being"
    and livesOn variesInAffection strictlyImmortal :: "'being \<Rightarrow> bool"
  assumes life: "livesOn soul"
    and change: "variesInAffection soul"
    and unchangeable: "\<forall>b. strictlyImmortal b \<longrightarrow> \<not> variesInAffection b"
  shows "\<exists>b. livesOn b \<and> \<not> strictlyImmortal b"
  using assms by metis

lemma unchanged_figure_with_changed_color_excludes_functional_identity:
  fixes before after :: "'state"
    and figure :: "'state \<Rightarrow> 'figure"
    and color :: "'state \<Rightarrow> 'color"
  assumes stable: "figure before = figure after"
    and changed: "color before \<noteq> color after"
  shows "\<not> (\<forall>s t. figure s = figure t \<longrightarrow> color s = color t)"
  using assms by metis

lemma spatial_indivisibility_does_not_imply_absolute_simplicity:
  fixes soul :: "'being"
    and unextended varied simple :: "'being \<Rightarrow> bool"
  assumes lacksBulk: "unextended soul"
    and affection: "varied soul"
    and uniform: "\<forall>b. simple b \<longrightarrow> \<not> varied b"
  shows "\<exists>b. unextended b \<and> \<not> simple b"
  using assms by metis

lemma absence_of_accidents_excludes_substance_in_the_subject_sense:
  fixes god :: "'being"
    and subject :: "'being \<Rightarrow> bool"
    and inheres :: "'accident \<Rightarrow> 'being \<Rightarrow> bool"
  assumes strictSense: "\<forall>b. subject b \<longrightarrow> (\<exists>a. inheres a b)"
    and simplicity: "\<forall>a. \<not> inheres a god"
  shows "\<not> subject god"
  using assms by metis

lemma personal_having_is_an_exception_to_identity_of_haver_and_had:
  fixes father son :: "'person"
    and hasRelative :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes relation: "hasRelative father son"
    and distinction: "father \<noteq> son"
  shows "\<not> (\<forall>a b. hasRelative a b \<longrightarrow> a = b)"
  using assms by metis

lemma a_temporal_effect_does_not_force_a_change_in_its_divine_maker:
  fixes maker creation :: "'being"
    and actsOn :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and changes immutable :: "'being \<Rightarrow> bool"
  assumes creates: "actsOn maker creation"
    and effect: "changes creation"
    and divine: "immutable maker"
    and immutableRule: "\<forall>x. immutable x \<longrightarrow> \<not> changes x"
  shows "\<not> (\<forall>agent effectObject. actsOn agent effectObject \<longrightarrow> changes effectObject \<longrightarrow> changes agent)"
  using assms by metis

lemma a_confirmed_angel_can_receive_immunity_from_sin_without_having_it_by_original_nature:
  fixes god angel :: "'being"
    and byNature byGrace canSinOriginally :: "'being \<Rightarrow> bool"
  assumes divine: "byNature god"
    and mutability: "canSinOriginally angel"
    and essential: "\<forall>x. byNature x \<longrightarrow> \<not> canSinOriginally x"
    and confirmation: "byGrace angel"
  shows "\<not> byNature angel \<and> byGrace angel \<and> god \<noteq> angel"
  using assms by metis

lemma the_whole_souls_awareness_of_a_local_impression_need_not_extend_the_impression_to_every_bodily_part:
  fixes point elsewhere :: "'part"
    and impression :: "'event"
    and wholeSoulPresent :: "'part \<Rightarrow> bool"
    and occurs :: "'part \<Rightarrow> 'event \<Rightarrow> bool"
    and perceivedByWhole :: "'event \<Rightarrow> bool"
  assumes presence: "\<forall>region. wholeSoulPresent region"
    and localEffect: "occurs point impression"
    and limited: "\<not> occurs elsewhere impression"
    and sensation: "\<forall>region e. wholeSoulPresent region \<longrightarrow> occurs region e \<longrightarrow> perceivedByWhole e"
  shows "perceivedByWhole impression \<and> \<not> (\<forall>region. occurs region impression) \<and> point \<noteq> elsewhere"
  using assms by metis

lemma the_universal_mutability_of_creatures_excludes_absolute_simplicity_even_in_an_unextended_creature:
  fixes soul :: "'being"
    and created mutable simple unextended :: "'being \<Rightarrow> bool"
  assumes creation: "created soul"
    and uncorporeal: "unextended soul"
    and change: "\<forall>x. created x \<longrightarrow> mutable x"
    and simplicity: "\<forall>x. simple x \<longrightarrow> \<not> mutable x"
  shows "(\<forall>x. created x \<longrightarrow> \<not> simple x) \<and> (unextended soul \<and> \<not> simple soul)"
  using assms by metis

lemma a_divine_name_bestowed_on_moses_does_not_reduce_the_words_divinity_by_birth_to_a_bestowed_title:
  fixes moses word :: "'bearer"
    and calledGod byNature byAppellation bornOfDivineNature :: "'bearer \<Rightarrow> bool"
  assumes twoNames: "calledGod moses \<and> calledGod word"
    and commission: "byAppellation moses"
    and merelyGiven: "\<forall>x. byAppellation x \<longrightarrow> \<not> byNature x"
    and generation: "bornOfDivineNature word"
    and properName: "\<forall>x. bornOfDivineNature x \<longrightarrow> byNature x"
  shows "(calledGod moses \<and> \<not> byNature moses) \<and> (calledGod word \<and> byNature word \<and> \<not> byAppellation word) \<and> \<not> (\<forall>x. calledGod x \<longrightarrow> byAppellation x)"
  using assms by metis

lemma lombards_appeal_to_subsisting_being_excludes_a_separable_mode_of_divine_existence:
  fixes being :: "'feature"
    and present :: "'stage \<Rightarrow> 'feature \<Rightarrow> bool"
    and separable subsistent :: "'feature \<Rightarrow> bool"
  assumes subsistence: "subsistent being"
    and character: "\<forall>q. subsistent q \<longrightarrow> (\<forall>t. present t q)"
    and stability: "\<forall>s t q. present s q \<longrightarrow> present t q"
    and separation: "\<forall>q. separable q \<longrightarrow> (\<exists>s t. present s q \<and> \<not> present t q)"
  shows "(subsistent being \<and> (\<forall>t. present t being) \<and> \<not> separable being) \<and> \<not> (\<exists>t. \<not> present t being)"
proof -
 have excluded: "\<forall>q. \<not> separable q"
  by (rule immutable_being_has_no_separable_accident[where has=present and separable=separable, OF stability separation])
 show ?thesis using excluded character subsistence by blast
qed

lemma the_spirits_hearing_in_the_future_tense_shares_the_origin_and_the_unbroken_duration_of_divine_knowledge:
  fixes past present future :: "'time"
    and hearing knowledge being :: "'aspect"
    and principle :: "'source"
    and held :: "'time \<Rightarrow> 'aspect \<Rightarrow> bool"
    and origin :: "'aspect \<Rightarrow> 'source"
  assumes meaning: "hearing = knowledge"
    and simple: "knowledge = being"
    and procession: "origin being = principle"
    and eternal: "\<forall>t. held t being"
  shows "(origin hearing = principle \<and> origin knowledge = principle) \<and> (held past hearing \<and> held present hearing \<and> held future hearing) \<and> \<not> (\<exists>t. \<not> held t knowledge)"
proof -
 have atTimes: "(held past being \<and> held present being \<and> held future being) \<and> \<not> (\<exists>t. \<not> held t being)"
  by (rule eternal_existence_excludes_an_earlier_or_later_absence[where past=past and present=present and future=future and existsAt="\<lambda>t. held t being", OF eternal])
 show ?thesis using atTimes meaning simple procession by simp
qed

lemma the_psalms_changing_heavens_and_jamess_unchanging_giver_distinguish_effect_and_agent:
  fixes god heavens :: "'being"
    and changes immutable :: "'being \<Rightarrow> bool"
    and actsOn :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes address: "actsOn god heavens"
    and psalm: "changes heavens"
    and james: "immutable god"
    and fixed: "\<forall>x. immutable x \<longrightarrow> \<not> changes x"
  shows "(changes heavens \<and> \<not> changes god) \<and> god \<noteq> heavens \<and> \<not> (\<forall>x y. actsOn x y \<longrightarrow> changes y \<longrightarrow> changes x)"
proof -
 have causal: "\<not> (\<forall>x y. actsOn x y \<longrightarrow> changes y \<longrightarrow> changes x)"
  by (rule a_temporal_effect_does_not_force_a_change_in_its_divine_maker[where maker=god and creation=heavens and actsOn=actsOn and changes=changes and immutable=immutable, OF address psalm james fixed])
 show ?thesis using causal psalm james fixed by blast
qed

lemma the_size_of_the_whole_and_a_smaller_constituent_exclude_the_strict_simplicity_of_a_body:
  fixes body constituent :: "'thing"
    and partOf :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and size :: "'thing \<Rightarrow> nat"
    and simple :: "'thing \<Rightarrow> bool"
  assumes belongs: "partOf constituent body"
    and smaller: "size constituent < size body"
    and criterion: "\<forall>x y. simple x \<longrightarrow> partOf y x \<longrightarrow> y = x"
  shows "constituent \<noteq> body \<and> (\<exists>y. partOf y body \<and> y \<noteq> body) \<and> \<not> simple body"
proof -
 have different: "constituent \<noteq> body" using smaller by auto
 show ?thesis using different belongs criterion by blast
qed

lemma two_changes_in_a_body_distinguish_magnitude_and_color_even_while_the_same_figure_persists:
  fixes before reduced original recolored :: "'state"
    and magnitude :: "'state \<Rightarrow> 'magnitude"
    and color :: "'state \<Rightarrow> 'colour"
    and figure :: "'state \<Rightarrow> 'figure"
  assumes smaller: "magnitude before \<noteq> magnitude reduced"
    and samePaint: "color before = color reduced"
    and sameShape: "figure before = figure reduced"
    and changedPaint: "color original \<noteq> color recolored"
    and sameSize: "magnitude original = magnitude recolored"
    and fixedShape: "figure original = figure recolored"
  shows "\<not> (\<forall>x y. color x = color y \<and> figure x = figure y \<longrightarrow> magnitude x = magnitude y) \<and> \<not> (\<forall>x y. magnitude x = magnitude y \<and> figure x = figure y \<longrightarrow> color x = color y)"
proof -
 have one: "(color before, figure before) = (color reduced, figure reduced)" using samePaint sameShape by simp
 have two: "(magnitude original, figure original) = (magnitude recolored, figure recolored)" using sameSize fixedShape by simp
 note first = unchanged_figure_with_changed_color_excludes_functional_identity[where figure="\<lambda>s. (color s, figure s)" and color=magnitude, OF one smaller]
 note second = unchanged_figure_with_changed_color_excludes_functional_identity[where figure="\<lambda>s. (magnitude s, figure s)" and color=color, OF two changedPaint]
 show ?thesis using first second by simp
qed

lemma a_hearer_can_believe_what_he_cannot_see_and_a_speakers_partial_sight_cannot_remove_that_condition:
  fixes hearer speaker :: "'mind"
    and teaching :: "'judgment"
    and belief insight :: "'mode"
    and grasps :: "'mind \<Rightarrow> 'judgment \<Rightarrow> 'mode \<Rightarrow> bool"
    and pure :: "'mind \<Rightarrow> bool"
    and speaksTo :: "'mind \<Rightarrow> 'mind \<Rightarrow> bool"
  assumes assent: "grasps hearer teaching belief"
    and unclean: "\<not> pure hearer"
    and condition: "\<forall>m. grasps m teaching insight \<longrightarrow> pure m"
    and speakerSees: "grasps speaker teaching insight"
    and address: "speaksTo speaker hearer"
  shows "belief \<noteq> insight \<and> \<not> grasps hearer teaching insight \<and> \<not> (\<forall>m. \<not> grasps m teaching insight) \<and> \<not> (\<forall>x y. grasps x teaching insight \<longrightarrow> speaksTo x y \<longrightarrow> grasps y teaching insight)"
proof -
 note distinction = the_counterexample_to_undifferentiated_knowledge_leaves_open_a_purity_condition_for_its_specified_object_and_mode[where impure=hearer and ordinary=teaching and highest=teaching and natural=belief and vision=insight and knows=grasps and pure=pure, OF assent unclean condition]
 have unable: "\<not> grasps hearer teaching insight" using distinction unclean by blast
 show ?thesis using distinction unable speakerSees address by blast
qed

lemma simplicity_of_each_of_the_three_does_not_identify_a_body_with_its_color_or_the_father_with_his_son:
  fixes father son body color :: "'being"
    and divine :: "'being \<Rightarrow> bool"
    and hasWithin hasRelative :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes fatherDivine: "divine father"
    and fatherAndSon: "hasRelative father son"
    and persons: "father \<noteq> son"
    and rule: "\<forall>p a. divine p \<longrightarrow> hasWithin p a \<longrightarrow> p = a"
    and colored: "hasWithin body color"
    and different: "body \<noteq> color"
  shows "(\<forall>a. hasWithin father a \<longrightarrow> father = a) \<and> \<not> divine body \<and> \<not> (\<forall>x y. hasWithin x y \<longrightarrow> x = y) \<and> \<not> (\<forall>x y. hasRelative x y \<longrightarrow> x = y)"
proof -
 note relative = personal_having_is_an_exception_to_identity_of_haver_and_had[where father=father and son=son and hasRelative=hasRelative, OF fatherAndSon persons]
 show ?thesis using relative rule fatherDivine colored different by blast
qed

lemma the_sealed_sons_possession_of_life_has_a_different_basis_from_a_body_receiving_an_impressed_figure:
  fixes son wax :: "'bearer"
    and sealed receivesShape lifeByBirth :: "'bearer \<Rightarrow> bool"
    and life :: "'bearer \<Rightarrow> 'bearer"
    and moldable :: "'bearer \<Rightarrow> bool"
  assumes sonSealed: "sealed son"
    and imprint: "sealed wax \<and> receivesShape wax"
    and material: "\<forall>x. receivesShape x \<longrightarrow> moldable x"
    and divine: "\<not> moldable son"
    and birth: "lifeByBirth son"
    and intrinsic: "\<forall>x. lifeByBirth x \<longrightarrow> life x = x"
  shows "(sealed son \<and> life son = son \<and> \<not> receivesShape son) \<and> (\<exists>x. sealed x \<and> receivesShape x) \<and> \<not> (\<forall>x. sealed x \<longrightarrow> receivesShape x)"
  using assms by metis

lemma the_sixth_divine_name_and_its_extended_gloss_have_distinct_grounds_for_comparing_creaturely_and_divine_being:
  fixes creator creature :: "'being"
    and actuallyIs begins mutable unqualifiedBeing :: "'being \<Rightarrow> bool"
  assumes facts: "actuallyIs creature \<and> mutable creature"
    and divine: "unqualifiedBeing creator"
    and qualification: "\<forall>x. unqualifiedBeing x \<longrightarrow> \<not> begins x \<and> \<not> mutable x"
  shows "(actuallyIs creature \<and> \<not> unqualifiedBeing creature) \<and> (\<not> begins creator \<and> \<not> mutable creator) \<and> creature \<noteq> creator"
using assms by auto

lemma the_three_exclusive_tense_readings_each_exclude_an_occasion_that_the_unbroken_divine_existence_covers:
  fixes past present future :: "'time"
    and existsAt :: "'time \<Rightarrow> bool"
  assumes always: "\<forall>t. existsAt t"
  shows "(\<not> (existsAt past \<and> \<not> existsAt present) \<and> \<not> (existsAt present \<and> \<not> existsAt past) \<and> \<not> (existsAt future \<and> \<not> existsAt present)) \<and> (existsAt past \<and> existsAt present \<and> existsAt future)"
proof -
 note actual = eternal_existence_excludes_an_earlier_or_later_absence[where past=past and present=present and future=future and existsAt=existsAt, OF always]
 show ?thesis using actual by blast
qed

lemma a_creature_can_remain_actually_unchanged_while_failing_the_stronger_condition_of_immutability:
  fixes creature god :: "'being"
    and actual alternative :: "'state"
    and has :: "'being \<Rightarrow> 'state \<Rightarrow> bool"
    and immutable :: "'being \<Rightarrow> bool"
  assumes now: "has creature actual"
    and openState: "\<not> has creature alternative"
    and stable: "\<forall>b s t. immutable b \<longrightarrow> has b s \<longrightarrow> has b t"
    and divine: "immutable god \<and> has god actual"
  shows "(has creature actual \<and> \<not> immutable creature) \<and> (has god alternative \<and> creature \<noteq> god)"
using assms by auto

lemma created_spirit_and_body_differ_as_to_spatial_motion_even_when_both_are_capable_of_temporal_change:
  fixes creator soul body :: "'being"
    and movesInTime movesInPlace :: "'being \<Rightarrow> bool"
  assumes spiritual: "movesInTime soul \<and> \<not> movesInPlace soul"
    and corporeal: "movesInTime body \<and> movesInPlace body"
    and divine: "\<not> movesInTime creator \<and> \<not> movesInPlace creator"
  shows "(\<exists>x. movesInTime x \<and> \<not> movesInPlace x) \<and> (\<exists>x. movesInTime x \<and> movesInPlace x) \<and> (soul \<noteq> body \<and> soul \<noteq> creator)"
using assms by auto

lemma dying_to_justice_and_dying_to_sin_are_opposed_changes_of_state_in_one_continuing_life:
  fixes first second :: "'state"
    and alive just sinful :: "'state \<Rightarrow> bool"
  assumes life: "alive first \<and> alive second"
    and passage: "just first \<and> sinful second"
    and opposition: "\<forall>t. sinful t \<longrightarrow> \<not> just t"
    and recovery: "\<exists>r. alive r \<and> just r \<and> \<not> sinful r"
  shows "(alive first \<and> alive second \<and> just first \<and> \<not> just second) \<and> (\<exists>r. alive r \<and> sinful second \<and> \<not> sinful r)"
using assms by auto

lemma divine_names_of_greatness_and_goodness_do_not_compose_their_referent_out_of_bodily_magnitude_and_a_quality:
  fixes great good :: "'name"
    and denotes :: "'name \<Rightarrow> 'reality"
    and god :: "'reality"
    and essential :: "'name \<Rightarrow> bool"
    and byBulk byQuality :: "'name \<Rightarrow> bool"
  assumes names: "great \<noteq> good"
    and meaning: "essential great \<and> essential good"
    and common: "\<forall>n. essential n \<longrightarrow> denotes n = god"
    and nonbodily: "\<not> byBulk great \<and> \<not> byQuality good"
  shows "(great \<noteq> good \<and> denotes great = denotes good) \<and> (\<not> byBulk great \<and> \<not> byQuality good)"
proof -
 note directly = essential_names_agree_despite_plurality[where wisdom=great and life=good and denotes=denotes and god=god and essential=essential]
 show ?thesis using directly names meaning common nonbodily by blast
qed

lemma a_rational_soul_can_subsist_without_the_virtues_whose_divine_names_refer_to_one_essence:
  fixes mind god :: "'being"
    and justice :: "'virtue"
    and existsInItself :: "'being \<Rightarrow> bool"
    and hasVirtue :: "'being \<Rightarrow> 'virtue \<Rightarrow> bool"
  assumes human: "existsInItself mind \<and> (\<forall>v. \<not> hasVirtue mind v)"
    and divine: "existsInItself god \<and> (\<forall>v. hasVirtue god v)"
  shows "(\<exists>b. existsInItself b \<and> \<not> hasVirtue b justice) \<and> mind \<noteq> god \<and> \<not> (\<forall>b. existsInItself b \<longrightarrow> hasVirtue b justice)"
using assms by auto

lemma creating_presiding_and_containing_do_not_require_need_posture_or_an_enveloping_garment_in_the_divine_agent:
  fixes creator :: "'being"
    and creates needs presides seated contains clothed :: "'being \<Rightarrow> bool"
  assumes acts: "creates creator \<and> presides creator \<and> contains creator"
    and removed: "\<not> needs creator \<and> \<not> seated creator \<and> \<not> clothed creator"
  shows "\<not> (\<forall>x. creates x \<longrightarrow> needs x) \<and> \<not> (\<forall>x. presides x \<longrightarrow> seated x) \<and> \<not> (\<forall>x. contains x \<longrightarrow> clothed x)"
using assms by auto

lemma being_everywhere_and_eternal_do_not_locate_the_creator_in_a_place_or_make_him_a_temporal_recipient_of_passions:
  fixes maker work :: "'being"
    and everywhere contained eternal successive changes suffers :: "'being \<Rightarrow> bool"
    and produces :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes ground: "everywhere maker \<and> eternal maker"
    and limits: "\<not> contained maker \<and> \<not> successive maker \<and> \<not> suffers maker"
    and effect: "produces maker work \<and> changes work"
  shows "(everywhere maker \<and> \<not> contained maker) \<and> (eternal maker \<and> \<not> successive maker) \<and> \<not> (\<forall>p q. produces p q \<longrightarrow> changes q \<longrightarrow> suffers p)"
using assms by auto

lemma being_the_subject_of_a_quality_and_being_the_goodness_predicated_of_oneself_have_different_conditions:
  fixes god :: "'being"
    and goodness :: "'feature"
    and referent :: "'feature \<Rightarrow> 'being"
    and inheres :: "'feature \<Rightarrow> 'being \<Rightarrow> bool"
  assumes essential: "referent goodness = god"
    and different: "\<forall>f x. inheres f x \<longrightarrow> referent f \<noteq> x"
  shows "\<not> inheres goodness god \<and> \<not> (\<forall>f x. referent f = x \<longrightarrow> inheres f x)"
using assms by auto

lemma the_ordinary_name_substance_can_signify_the_divine_essence_without_making_it_a_subject_for_inhering_features:
  fixes god :: "'being"
    and ordinary strict :: "'word"
    and names :: "'word \<Rightarrow> 'being \<Rightarrow> bool"
    and subject :: "'being \<Rightarrow> bool"
  assumes custom: "names ordinary god"
    and technical: "\<forall>x. names strict x \<longrightarrow> subject x"
    and simple: "\<not> subject god"
  shows "(names ordinary god \<and> \<not> names strict god) \<and> ordinary \<noteq> strict"
using assms by auto

lemma a_whole_which_is_life_light_and_power_throughout_cannot_depend_on_the_opposed_constituents_of_a_corporeal_composite:
  fixes god :: "'being"
    and constituent :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and living strong light :: "'being \<Rightarrow> bool"
  assumes throughout: "\<forall>p. constituent p god \<longrightarrow> living p \<and> strong p \<and> light p"
  shows "\<not> (\<exists>p. constituent p god \<and> \<not> living p) \<and> \<not> (\<exists>p. constituent p god \<and> \<not> strong p) \<and> \<not> (\<exists>p. constituent p god \<and> \<not> light p)"
using assms by auto

lemma the_accidental_description_of_human_nature_comes_through_its_material_subject_in_boethiuss_comparison:
  fixes divinity humanity :: "'form"
    and earthly :: "'matter"
    and color :: "'feature"
    and underlies :: "'matter \<Rightarrow> 'form \<Rightarrow> bool"
    and supports :: "'matter \<Rightarrow> 'feature \<Rightarrow> bool"
    and attributed :: "'feature \<Rightarrow> 'form \<Rightarrow> bool"
  assumes exampleCase: "underlies earthly humanity \<and> supports earthly color"
    and transfer: "\<forall>m f a. underlies m f \<longrightarrow> supports m a \<longrightarrow> attributed a f"
    and condition: "\<forall>a f. attributed a f \<longrightarrow> (\<exists>m. underlies m f)"
    and pure: "\<forall>m. \<not> underlies m divinity"
  shows "attributed color humanity \<and> \<not> attributed color divinity \<and> humanity \<noteq> divinity"
using assms by blast

lemma being_unable_to_lose_a_possession_and_being_identical_to_what_one_has_are_distinct_tests_for_simplicity:
  fixes holder god :: "'bearer"
    and kept divine :: "'content"
    and has :: "'bearer \<Rightarrow> 'content \<Rightarrow> 'time \<Rightarrow> bool"
    and whatIs :: "'bearer \<Rightarrow> 'content"
  assumes retained: "\<forall>t. has holder kept t"
    and other: "whatIs holder \<noteq> kept"
    and identity: "whatIs god = divine"
    and permanent: "\<forall>t. has god divine t"
  shows "(\<exists>b x. (\<forall>t. has b x t) \<and> whatIs b \<noteq> x) \<and> (whatIs god = divine \<and> (\<forall>t. has god divine t))"
using assms by auto

lemma a_relative_son_and_an_intrinsic_life_prevent_treating_one_divine_substance_as_three_names_for_one_person:
  fixes father son :: "'person"
    and life nature :: "'person \<Rightarrow> 'nature"
    and hasRelative :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes intrinsic: "life father = nature father"
    and personal: "hasRelative father son \<and> hasRelative son father"
    and different: "father \<noteq> son"
  shows "(life father = nature father \<and> hasRelative son father) \<and> \<not> (\<forall>p q. hasRelative p q \<longrightarrow> p = q) \<and> \<not> (\<exists>p. p = father \<and> p = son)"
proof -
 note exception = personal_having_is_an_exception_to_identity_of_haver_and_had[where father=father and son=son and hasRelative=hasRelative, OF personal[THEN conjunct1] different]
 show ?thesis using exception personal different intrinsic by auto
qed

lemma contrasting_the_fallen_and_the_faithful_angels_separates_original_possibility_of_sin_from_its_exercise:
  fixes fallen faithful :: "'angel"
    and creation confirmation :: "'stage"
    and sins canSin :: "'angel \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes fall: "sins fallen creation"
    and possible: "\<forall>a t. sins a t \<longrightarrow> canSin a t"
    and stood: "\<not> sins faithful creation \<and> canSin faithful creation"
    and gift: "\<not> canSin faithful confirmation"
  shows "(canSin fallen creation \<and> canSin faithful creation) \<and> \<not> (\<forall>a. canSin a creation \<longrightarrow> sins a creation) \<and> (fallen \<noteq> faithful \<and> creation \<noteq> confirmation)"
using assms by auto

lemma equal_remembrance_and_different_joy_show_that_affection_is_not_fixed_by_remembrance_alone:
  fixes s t :: "'state"
    and memory joy :: "'state \<Rightarrow> nat"
  assumes steady: "memory s = memory t"
    and varied: "joy s < joy t"
  shows "(\<not> (\<exists>f::nat \<Rightarrow> nat. \<forall>a. joy a = f (memory a))) \<and> s \<noteq> t"
using assms by (auto, metis less_irrefl)

lemma if_every_intrinsic_reality_is_the_same_as_what_god_is_then_two_different_intrinsic_constituents_cannot_be_counted:
  fixes god :: "'being"
    and intrinsic :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes one: "\<forall>x. intrinsic x god \<longrightarrow> x = god"
  shows "(\<forall>x y. intrinsic x god \<longrightarrow> intrinsic y god \<longrightarrow> x = y) \<and> \<not> (\<exists>x y. intrinsic x god \<and> intrinsic y god \<and> x \<noteq> y)"
using assms by auto

lemma one_can_exclude_an_unworthy_predication_while_still_lacking_a_complete_understanding_of_divine_truth:
  fixes falseImage intrinsicTruth :: "'claim"
    and trueOfGod canJudge :: "'claim \<Rightarrow> bool"
  assumes correction: "\<not> trueOfGod falseImage"
    and recognized: "canJudge falseImage"
    and real: "trueOfGod intrinsicTruth"
    and openQuestion: "\<not> canJudge intrinsicTruth"
  shows "(\<exists>c. canJudge c \<and> \<not> trueOfGod c) \<and> \<not> (\<forall>c. trueOfGod c \<longrightarrow> canJudge c) \<and> falseImage \<noteq> intrinsicTruth"
using assms by auto

end
