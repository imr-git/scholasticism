theory Lombard_Mercy_Tribunal_And_Manifestation_Arguments
  imports Lombard_Resurrection_Memory_And_Suffrages_Arguments
begin

lemma punishment_less_than_desert_can_continue_without_final_release:
  fixes penalty :: "'time \<Rightarrow> nat"
    and desert :: "nat"
  assumes enduring: "\<forall>t. 0 < penalty t"
    and mitigated: "\<forall>t. penalty t < desert"
  shows "(\<forall>t. penalty t < desert) \<and> \<not> (\<exists>t. penalty t = 0)"
using assms by auto

lemma goodness_toward_one_without_misery_distinguishes_beneficence_from_relief:
  fixes angel :: "'person"
    and benefits inMisery relieved :: "'person \<Rightarrow> bool"
  assumes gift: "benefits angel"
    and heaven: "\<not> inMisery angel"
    and properMercy: "\<forall>p. relieved p \<longrightarrow> inMisery p"
  shows "\<exists>p. benefits p \<and> \<not> relieved p"
  using assms by metis

lemma pauls_place_among_the_judges_excludes_restriction_to_the_original_twelve:
  fixes paul :: "'person"
    and judges originalTwelve :: "'person \<Rightarrow> bool"
  assumes promised: "judges paul"
    and laterApostle: "\<not> originalTwelve paul"
  shows "\<not> (\<forall>p. judges p \<longrightarrow> originalTwelve p)"
  using assms by metis

lemma the_resurrection_call_precedes_the_ministerial_gathering_without_erasing_distinct_ends:
  fixes just unjust :: "'person"
    and hears rises toLife gathered :: "'person \<Rightarrow> bool"
  assumes call: "\<forall>p. hears p"
    and power: "\<forall>p. hears p \<longrightarrow> rises p"
    and life: "toLife just"
    and judicial: "\<not> toLife unjust"
    and ministry: "\<forall>p. rises p \<longrightarrow> toLife p \<longrightarrow> gathered p"
  shows "(\<exists>p. rises p \<and> gathered p) \<and> (\<exists>p. rises p \<and> \<not> toLife p)"
proof -
  have result: "(\<forall>p. rises p) \<and> (\<exists>p. rises p \<and> toLife p) \<and> (\<exists>p. rises p \<and> \<not> toLife p)"
    by (rule the_voice_that_raises_everyone_does_not_assign_everyone_the_same_end[where just=just and unjust=unjust and hears=hears and rises=rises and toLife=toLife, OF call power life judicial])
  show ?thesis using result ministry life by blast
qed

lemma ending_government_within_each_order_does_not_decide_cross_order_torment:
  fixes demon human :: "'agent"
    and sameOrder governs :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes separateOrders: "\<not> sameOrder demon human"
    and endOfPeerRule: "\<forall>x y. sameOrder x y \<longrightarrow> \<not> governs x y"
    and hypothesis: "governs demon human"
  shows "(\<forall>x y. sameOrder x y \<longrightarrow> \<not> governs x y) \<and> (\<exists>x y. \<not> sameOrder x y \<and> governs x y)"
  using assms by metis

lemma recognition_of_the_crucified_does_not_require_seeing_him_in_his_former_weakness:
  fixes pierced judge :: "'person"
    and seen glorified presentlyWeak :: "'person \<Rightarrow> bool"
  assumes identity: "judge = pierced"
    and appearance: "seen judge"
    and glory: "glorified judge"
    and transformation: "\<forall>p. glorified p \<longrightarrow> \<not> presentlyWeak p"
  shows "seen pierced \<and> \<not> presentlyWeak pierced"
  using assms by metis

lemma the_absence_of_need_for_created_light_does_not_entail_its_extinction:
  fixes sun :: "'light"
    and shines needed :: "'light \<Rightarrow> bool"
  assumes radiance: "shines sun"
    and sufficientLight: "\<not> needed sun"
  shows "\<not> (\<forall>x. \<not> needed x \<longrightarrow> \<not> shines x)"
  using assms by metis

lemma justice_and_mercy_can_signify_one_essence_with_distinct_creaturely_effects:
  fixes justice mercy :: "'name"
    and divine :: "'essence"
    and signifies :: "'name \<Rightarrow> 'essence"
    and effect :: "'name \<Rightarrow> 'effect"
  assumes justEssence: "signifies justice = divine"
    and mercifulEssence: "signifies mercy = divine"
    and roles: "effect justice \<noteq> effect mercy"
  shows "signifies justice = signifies mercy \<and> \<not> (\<forall>x y. signifies x = signifies y \<longrightarrow> effect x = effect y)"
  using assms by metis

lemma instantaneous_resurrection_does_not_by_itself_fix_the_duration_of_judgment:
  fixes resurrection judgmentEvent :: "'event"
    and duration :: "'event \<Rightarrow> nat"
  assumes instant: "duration resurrection = 0"
    and alternative: "0 < duration judgmentEvent"
  shows "resurrection \<noteq> judgmentEvent \<and> \<not> (\<forall>e. duration e = duration resurrection)"
  using instant alternative by (metis less_irrefl)

lemma ascribing_resurrection_to_christs_humanity_does_not_assign_it_the_same_vivifying_power:
  fixes human divine :: "'nature"
    and attributedTo hasVivifyingPower :: "'nature \<Rightarrow> bool"
  assumes meritAndVoice: "attributedTo human"
    and source: "hasVivifyingPower divine"
    and humanLimit: "\<not> hasVivifyingPower human"
  shows "(\<exists>n. attributedTo n \<and> \<not> hasVivifyingPower n) \<and> human \<noteq> divine"
  using assms by metis

lemma a_judgment_seat_in_the_air_excludes_its_placement_on_the_floor_of_the_valley:
  fixes seat valleyFloor :: "'place"
    and aerial :: "'place \<Rightarrow> bool"
  assumes above: "aerial seat"
    and ground: "\<not> aerial valleyFloor"
  shows "seat \<noteq> valleyFloor"
  using assms by metis

lemma consistent_interpretation_of_eternal_in_matthew_links_the_duration_of_punishment_and_beatitude:
  fixes punishment beatitude :: "'reading"
    and endless :: "'reading \<Rightarrow> bool"
  assumes parallel: "endless punishment \<longleftrightarrow> endless beatitude"
    and life: "endless beatitude"
  shows "endless punishment \<and> \<not> (\<not> endless punishment \<and> endless beatitude)"
  using assms by metis

lemma profession_without_works_and_open_infidelity_can_end_alike_under_different_forms_of_judgment:
  fixes professing openlyUnbelieving :: "'person"
    and professes lacksWorks publiclyCondemned reproved perishes :: "'person \<Rightarrow> bool"
  assumes profession: "professes professing"
    and neglect: "lacksWorks professing"
    and examination: "\<forall>p. professes p \<longrightarrow> lacksWorks p \<longrightarrow> reproved p \<and> perishes p"
    and manifest: "publiclyCondemned openlyUnbelieving"
    and antecedent: "\<forall>p. publiclyCondemned p \<longrightarrow> \<not> reproved p \<and> perishes p"
  shows "(reproved professing \<and> perishes professing) \<and> (\<not> reproved openlyUnbelieving \<and> perishes openlyUnbelieving) \<and> \<not> (\<forall>p. perishes p \<longrightarrow> reproved p)"
  using assms by metis

lemma the_final_separation_changes_the_disposition_of_the_two_orders_now_mixed:
  fixes present future :: "'time"
    and mixed separated :: "'time \<Rightarrow> bool"
  assumes current: "mixed present"
    and verdict: "separated future"
    and opposition: "\<forall>t. separated t \<longrightarrow> \<not> mixed t"
  shows "\<not> mixed future \<and> present \<noteq> future"
  using assms by metis

lemma a_mitigation_of_enduring_punishment_is_compatible_with_the_parallel_eternity_of_judgment_and_life:
  fixes punishment beatitude :: "'reading"
    and endless :: "'reading \<Rightarrow> bool"
    and penalty :: "'time \<Rightarrow> nat"
    and desert :: "nat"
  assumes parallel: "endless punishment \<longleftrightarrow> endless beatitude"
    and life: "endless beatitude"
    and endures: "\<forall>t. 0 < penalty t"
    and mercy: "\<forall>t. penalty t < desert"
  shows "endless punishment \<and> (\<forall>t. penalty t < desert) \<and> \<not> (\<exists>t. penalty t = 0)"
proof -
 have duration: "endless punishment \<and> \<not> (\<not> endless punishment \<and> endless beatitude)"
  by (rule consistent_interpretation_of_eternal_in_matthew_links_the_duration_of_punishment_and_beatitude[where punishment=punishment and beatitude=beatitude and endless=endless, OF parallel life])
 have severity: "(\<forall>t. penalty t < desert) \<and> \<not> (\<exists>t. penalty t = 0)"
  by (rule punishment_less_than_desert_can_continue_without_final_release[where penalty=penalty and desert=desert, OF endures mercy])
 show ?thesis using duration severity by blast
qed

lemma justice_and_mercy_as_essential_predications_share_the_godhead_in_each_person_while_their_creaturely_descriptions_can_differ:
  fixes justiceTerm mercyTerm nature :: "'person \<Rightarrow> 'essence"
    and divine :: "'essence"
    and judicialEffect mercifulEffect :: "'effect"
  assumes justEssential: "\<forall>p. justiceTerm p = nature p"
    and mercifulEssential: "\<forall>p. mercyTerm p = nature p"
    and common: "\<forall>p. nature p = divine"
    and difference: "judicialEffect \<noteq> mercifulEffect"
  shows "(\<forall>p. justiceTerm p = mercyTerm p) \<and> (\<forall>p q. mercyTerm p = mercyTerm q) \<and> judicialEffect \<noteq> mercifulEffect"
proof -
 have shared: "(\<forall>p. justiceTerm p = mercyTerm p) \<and> (\<forall>p q. mercyTerm p = mercyTerm q)"
  by (rule two_singular_predicates_can_designate_one_essence_in_each_person[where godTerm=justiceTerm and personTerm=mercyTerm and nature=nature and deity=divine, OF justEssential mercifulEssential common])
 show ?thesis using shared difference by blast
qed

lemma the_heavens_depend_on_divine_governance_in_the_absence_of_misery_in_the_strict_sense_of_mercy:
  fixes heavenly :: "'recipient"
    and benefits miserable relieved governed :: "'recipient \<Rightarrow> bool"
  assumes gift: "benefits heavenly"
    and blessed: "\<not> miserable heavenly"
    and properMercy: "\<forall>p. relieved p \<longrightarrow> miserable p"
    and dependence: "governed heavenly"
  shows "(governed heavenly \<and> \<not> relieved heavenly) \<and> (\<exists>p. benefits p \<and> \<not> relieved p)"
proof -
 have separation: "\<exists>p. benefits p \<and> \<not> relieved p"
  by (rule goodness_toward_one_without_misery_distinguishes_beneficence_from_relief[where angel=heavenly and benefits=benefits and inMisery=miserable and relieved=relieved, OF gift blessed properMercy])
 show ?thesis using separation dependence blessed properMercy by blast
qed

lemma a_hidden_sign_of_equity_can_satisfy_the_second_schools_universal_claim_without_being_an_open_effect_of_equity:
  fixes work :: "'work"
    and openMercy openEquity equitySign :: "'work \<Rightarrow> bool"
    and oneEssence :: "bool"
  assumes unity: "oneEssence"
    and clemency: "openMercy work"
    and hidden: "\<not> openEquity work"
    and signs: "\<forall>w. equitySign w"
  shows "(oneEssence \<and> \<not> (\<forall>w. openMercy w \<longrightarrow> openEquity w)) \<and> (equitySign work \<and> \<not> openEquity work)"
proof -
 have appearances: "oneEssence \<and> \<not> (\<forall>w. openMercy w \<longrightarrow> openEquity w)"
  by (rule hidden_equity_distinguishes_manifestation_from_divine_simplicity[where work=work and manifestMercy=openMercy and manifestEquity=openEquity and unity=oneEssence, OF unity clemency hidden])
 show ?thesis using appearances signs hidden by blast
qed

datatype final_judgment_order = Examined_Reigns | Examined_Perishes |
  Unexamined_Reigns | Unexamined_Perishes

fun hearing_and_outcome :: "final_judgment_order \<Rightarrow> bool \<times> bool" where
  "hearing_and_outcome Examined_Reigns = (True, True)"
| "hearing_and_outcome Examined_Perishes = (True, False)"
| "hearing_and_outcome Unexamined_Reigns = (False, True)"
| "hearing_and_outcome Unexamined_Perishes = (False, False)"

fun order_from_hearing_and_outcome :: "bool \<times> bool \<Rightarrow> final_judgment_order" where
  "order_from_hearing_and_outcome (True, True) = Examined_Reigns"
| "order_from_hearing_and_outcome (True, False) = Examined_Perishes"
| "order_from_hearing_and_outcome (False, True) = Unexamined_Reigns"
| "order_from_hearing_and_outcome (False, False) = Unexamined_Perishes"

lemma the_four_reported_orders_are_exhausted_by_outcome_and_restricted_examination:
  "order_from_hearing_and_outcome (hearing_and_outcome order) = order"
  by (cases order) simp_all

lemma each_combination_of_restricted_examination_and_destiny_has_its_own_order:
  "\<exists>!order. hearing_and_outcome order = (examined, reigns)"
proof (rule ex1I[where a="order_from_hearing_and_outcome (examined, reigns)"])
  show "hearing_and_outcome (order_from_hearing_and_outcome (examined, reigns)) = (examined, reigns)"
    by (cases examined; cases reigns) simp_all
next
  fix other
  assume representation: "hearing_and_outcome other = (examined, reigns)"
  show "other = order_from_hearing_and_outcome (examined, reigns)"
    using the_four_reported_orders_are_exhausted_by_outcome_and_restricted_examination[of other] representation by simp
qed

lemma the_end_of_all_peer_rule_has_models_with_and_without_a_cross_order_office:
  "(\<exists>office :: bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>x. \<not> office x x) \<and> office False True) \<and>
   (\<exists>office :: bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>x. \<not> office x x) \<and> \<not> office False True)"
proof
  show "\<exists>office :: bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>x. \<not> office x x) \<and> office False True"
    by (rule exI[where x="\<lambda>x y. \<not> x \<and> y"]) simp
  show "\<exists>office :: bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>x. \<not> office x x) \<and> \<not> office False True"
    by (rule exI[where x="\<lambda>x y. False"]) simp
qed

lemma the_promised_seat_of_a_saint_exercises_received_authority_while_the_sons_seat_manifests_his_equality:
  fixes christ saint :: "'person"
    and enthroned receivesAuthority manifestsEquality :: "'person \<Rightarrow> bool"
  assumes victory: "enthroned christ"
    and equalSon: "manifestsEquality christ"
    and promise: "enthroned saint"
    and commission: "receivesAuthority saint"
    and creature: "\<not> manifestsEquality saint"
  shows "(enthroned christ \<and> manifestsEquality christ) \<and> (enthroned saint \<and> receivesAuthority saint) \<and> \<not> (\<forall>p. enthroned p \<longrightarrow> manifestsEquality p)"
  using assms by metis

lemma the_worlds_changed_appearance_and_the_selective_purification_of_the_saints_do_not_entail_universal_destruction:
  fixes before after :: "'stage"
    and worldMatter :: "'stage \<Rightarrow> 'substance"
    and worldForm :: "'stage \<Rightarrow> 'form"
    and saint :: "'person"
    and needsPurging disturbed :: "'person \<Rightarrow> bool"
  assumes persistence: "worldMatter before = worldMatter after"
    and change: "worldForm before \<noteq> worldForm after"
    and cleansed: "\<not> needsPurging saint"
    and exception: "\<forall>p. \<not> needsPurging p \<longrightarrow> \<not> disturbed p"
  shows "(worldMatter before = worldMatter after \<and> before \<noteq> after) \<and> (\<exists>p. \<not> disturbed p)"
  using assms by metis

lemma the_common_divine_judgment_and_the_unique_visible_humanity_distinguish_who_acts_from_who_appears:
  fixes father son spirit :: "'person"
    and lastJudgment :: "'work"
    and acts named :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and visible :: "'person \<Rightarrow> bool"
  assumes distinct: "father \<noteq> son"
    and commonAct: "acts father lastJudgment \<and> acts son lastJudgment"
    and third: "acts spirit lastJudgment"
    and specialName: "named son lastJudgment"
    and appearing: "visible son"
    and unique: "\<forall>p. visible p \<longrightarrow> p = son"
  shows "(named son lastJudgment \<and> \<not> (\<forall>p. acts p lastJudgment \<longrightarrow> p = son)) \<and> (visible son \<and> \<not> visible father) \<and> acts spirit lastJudgment"
proof -
 have attr: "named son lastJudgment \<and> (\<exists>p. p \<noteq> son \<and> acts p lastJudgment) \<and> \<not> (\<forall>p. acts p lastJudgment \<longrightarrow> p = son)"
  by (rule appropriating_remission_to_the_spirit_does_not_confine_its_operation_to_him[where father=father and spirit=son and remission=lastJudgment and operates=acts and speciallyNamed=named, OF distinct commonAct specialName])
 show ?thesis using attr appearing unique distinct third by blast
qed

lemma the_passion_and_the_human_voice_ground_two_attributions_without_making_the_human_nature_the_source_of_life:
  fixes human divine :: "'nature"
    and attributed power passion voice :: "'nature \<Rightarrow> bool"
  assumes passionIn: "passion human"
    and utterance: "voice human"
    and economic: "\<forall>n. passion n \<longrightarrow> voice n \<longrightarrow> attributed n"
    and divinePower: "power divine"
    and limit: "\<not> power human"
  shows "(attributed human \<and> passion human \<and> voice human) \<and> human \<noteq> divine"
proof -
 have humanReference: "attributed human" using economic passionIn utterance by blast
 have natures: "(\<exists>n. attributed n \<and> \<not> power n) \<and> human \<noteq> divine"
  by (rule ascribing_resurrection_to_christs_humanity_does_not_assign_it_the_same_vivifying_power[where human=human and divine=divine and attributedTo=attributed and hasVivifyingPower=power, OF humanReference divinePower limit])
 show ?thesis using humanReference passionIn utterance natures by blast
qed

lemma an_eclipse_before_the_advent_and_being_outshone_at_the_advent_differ_in_both_time_and_cause:
  fixes before arrival after :: "'stage"
    and eclipsed outshone shines withoutNight :: "'stage \<Rightarrow> bool"
  assumes preceding: "eclipsed before"
    and greater: "outshone arrival"
    and maintained: "\<not> eclipsed arrival"
    and restored: "shines after"
    and continuous: "withoutNight after"
  shows "before \<noteq> arrival \<and> (outshone arrival \<and> \<not> eclipsed arrival) \<and> (shines after \<and> withoutNight after)"
  using assms by metis

lemma the_second_reading_of_isaiah_allows_a_luminary_to_shine_without_setting_or_serving_the_blessed_as_their_light:
  fixes sun :: "'light"
    and shines needed sets :: "'light \<Rightarrow> bool"
  assumes radiance: "shines sun"
    and divineLight: "\<not> needed sun"
    and station: "\<not> sets sun"
  shows "(shines sun \<and> \<not> sets sun) \<and> \<not> (\<forall>x. \<not> needed x \<longrightarrow> \<not> shines x)"
proof -
 have reading: "\<not> (\<forall>x. \<not> needed x \<longrightarrow> \<not> shines x)"
  by (rule the_absence_of_need_for_created_light_does_not_entail_its_extinction[where sun=sun and shines=shines and needed=needed, OF radiance divineLight])
 show ?thesis using reading radiance station by blast
qed

lemma the_distribution_of_mercy_and_judgment_over_the_two_periods_does_not_exclude_mercy_in_future_judgment:
  fixes now after :: "'stage"
    and call openJudgment relief :: "'act"
    and at :: "'act \<Rightarrow> 'stage \<Rightarrow> bool"
    and merciful judicial :: "'act \<Rightarrow> bool"
  assumes calling: "at call now"
    and callEnds: "\<not> at call after"
    and mercy: "merciful call"
    and sentence: "at openJudgment after"
    and verdict: "judicial openJudgment"
    and aid: "at relief after"
    and mitigation: "merciful relief"
  shows "(at call now \<and> merciful call \<and> \<not> at call after) \<and> (at openJudgment after \<and> judicial openJudgment) \<and> now \<noteq> after \<and> \<not> (\<forall>a. merciful a \<longrightarrow> \<not> at a after)"
  using assms by blast

lemma the_truth_of_the_verdict_and_the_absence_of_release_do_not_exclude_mitigating_mercy:
  fixes occasion :: "'time"
    and penalty :: "'time \<Rightarrow> nat"
    and desert :: "nat"
    and delivered mercyByRelief trueVerdict :: "'time \<Rightarrow> bool"
  assumes enduring: "\<forall>t. 0 < penalty t"
    and mitigated: "\<forall>t. penalty t < desert"
    and release: "\<forall>t. delivered t \<longrightarrow> penalty t = 0"
    and leniency: "\<forall>t. penalty t < desert \<longrightarrow> mercyByRelief t"
    and justice: "trueVerdict occasion"
  shows "trueVerdict occasion \<and> \<not> delivered occasion \<and> mercyByRelief occasion \<and> \<not> (\<forall>t. \<not> delivered t \<longrightarrow> \<not> mercyByRelief t)"
proof -
  have result: "(\<forall>t. penalty t < desert) \<and> \<not> (\<exists>t. penalty t = 0)"
    by (rule punishment_less_than_desert_can_continue_without_final_release[where penalty=penalty and desert=desert, OF enduring mitigated])
  show ?thesis using result release leniency justice by blast
qed

lemma cassiodorus_on_mercy_in_every_divine_judgment_includes_the_punishment_of_the_wicked:
  fixes sentence :: "'act"
    and divineJudgment punishesWicked just merciful pious :: "'act \<Rightarrow> bool"
  assumes caseData: "punishesWicked sentence"
    and judicial: "\<forall>a. punishesWicked a \<longrightarrow> divineJudgment a"
    and justice: "\<forall>a. divineJudgment a \<longrightarrow> just a"
    and cassiodorus: "\<forall>a. divineJudgment a \<longrightarrow> merciful a \<and> pious a"
  shows "(\<forall>a. punishesWicked a \<longrightarrow> just a \<and> merciful a \<and> pious a) \<and> \<not> (\<forall>a. punishesWicked a \<longrightarrow> \<not> merciful a)"
  using assms by metis

lemma the_alternatives_of_mercy_and_judgment_together_with_their_inseparability_apply_both_to_every_divine_work:
  fixes divineWork mercy equitableJudgment :: "'work \<Rightarrow> bool"
  assumes alternatives: "\<forall>w. divineWork w \<longrightarrow> mercy w \<or> equitableJudgment w"
    and withJustice: "\<forall>w. divineWork w \<longrightarrow> mercy w \<longrightarrow> equitableJudgment w"
    and withMercy: "\<forall>w. divineWork w \<longrightarrow> equitableJudgment w \<longrightarrow> mercy w"
  shows "\<forall>w. divineWork w \<longrightarrow> mercy w \<and> equitableJudgment w"
  using assms by blast

lemma the_two_advents_can_display_different_aspects_while_each_work_contains_both_mercy_and_equity:
  fixes first second :: "'work"
    and divineWork mercy equity showsMercy showsEquity :: "'work \<Rightarrow> bool"
  assumes advents: "divineWork first \<and> divineWork second"
    and display: "showsMercy first \<and> showsEquity second"
    and alternatives: "\<forall>w. divineWork w \<longrightarrow> mercy w \<or> equity w"
    and withEquity: "\<forall>w. divineWork w \<longrightarrow> mercy w \<longrightarrow> equity w"
    and withMercy: "\<forall>w. divineWork w \<longrightarrow> equity w \<longrightarrow> mercy w"
  shows "(showsMercy first \<and> equity first) \<and> (showsEquity second \<and> mercy second) \<and> (\<forall>w. divineWork w \<longrightarrow> mercy w \<and> equity w) \<and> (\<forall>w. divineWork w \<longrightarrow> \<not> showsEquity w \<longrightarrow> \<not> (equity w \<longrightarrow> showsEquity w))"
proof -
 have both: "\<forall>w. divineWork w \<longrightarrow> mercy w \<and> equity w"
  by (rule the_alternatives_of_mercy_and_judgment_together_with_their_inseparability_apply_both_to_every_divine_work[where divineWork=divineWork and mercy=mercy and equitableJudgment=equity, OF alternatives withEquity withMercy])
 show ?thesis using both advents display by blast
qed

lemma ways_of_approaching_god_classify_human_merits_under_justice_in_avoiding_evil_or_mercy_in_doing_good:
  fixes meritorious avoidsEvil doesGood belongsToJustice belongsToMercy :: "'deed \<Rightarrow> bool"
  assumes rangeOfMerit: "\<forall>d. meritorious d \<longrightarrow> avoidsEvil d \<or> doesGood d"
    and regardingEvil: "\<forall>d. avoidsEvil d \<longrightarrow> belongsToJustice d"
    and regardingGood: "\<forall>d. doesGood d \<longrightarrow> belongsToMercy d"
  shows "(\<forall>d. meritorious d \<longrightarrow> belongsToJustice d \<or> belongsToMercy d) \<and> (\<forall>d. meritorious d \<longrightarrow> \<not> belongsToJustice d \<longrightarrow> doesGood d \<and> belongsToMercy d)"
  using assms by blast

lemma covering_all_works_by_just_or_merciful_effects_does_not_yet_give_both_effects_in_each:
  fixes lenient punitive :: "'work"
    and divineWork mercifulEffect justEffect :: "'work \<Rightarrow> bool"
  assumes works: "divineWork lenient \<and> divineWork punitive"
    and cover: "\<forall>w. divineWork w \<longrightarrow> mercifulEffect w \<or> justEffect w"
    and firstCase: "\<not> justEffect lenient"
    and secondCase: "\<not> mercifulEffect punitive"
  shows "(mercifulEffect lenient \<and> justEffect punitive) \<and> lenient \<noteq> punitive \<and> \<not> (\<forall>w. divineWork w \<longrightarrow> mercifulEffect w \<and> justEffect w)"
  using assms by metis

lemma the_first_schools_universal_adverbs_can_hold_of_every_work_with_differentiated_effects:
  fixes lenient punitive :: "'work"
    and divineWork mercifulEffect justEffect fromJustWill fromMercifulWill :: "'work \<Rightarrow> bool"
  assumes works: "divineWork lenient \<and> divineWork punitive"
    and cover: "\<forall>w. divineWork w \<longrightarrow> mercifulEffect w \<or> justEffect w"
    and firstCase: "\<not> justEffect lenient"
    and secondCase: "\<not> mercifulEffect punitive"
    and oneWill: "\<forall>w. divineWork w \<longrightarrow> fromJustWill w \<and> fromMercifulWill w"
  shows "(\<forall>w. divineWork w \<longrightarrow> fromJustWill w \<and> fromMercifulWill w) \<and> (mercifulEffect lenient \<and> justEffect punitive) \<and> \<not> (\<forall>w. divineWork w \<longrightarrow> mercifulEffect w \<and> justEffect w)"
proof -
 have split: "(mercifulEffect lenient \<and> justEffect punitive) \<and> lenient \<noteq> punitive \<and> \<not> (\<forall>w. divineWork w \<longrightarrow> mercifulEffect w \<and> justEffect w)"
  by (rule covering_all_works_by_just_or_merciful_effects_does_not_yet_give_both_effects_in_each[where lenient=lenient and punitive=punitive and divineWork=divineWork and mercifulEffect=mercifulEffect and justEffect=justEffect, OF works cover firstCase secondCase])
 show ?thesis using split oneWill by blast
qed

lemma justice_sometimes_manifest_with_clemency_hidden_completes_the_second_schools_reciprocal_case:
  fixes lenient punitive :: "'work"
    and openMercy openEquity mercySign equitySign :: "'work \<Rightarrow> bool"
    and oneEssence :: "bool"
  assumes unity: "oneEssence"
    and firstCase: "openMercy lenient \<and> \<not> openEquity lenient"
    and secondCase: "openEquity punitive \<and> \<not> openMercy punitive"
    and signs: "\<forall>w. mercySign w \<and> equitySign w"
  shows "(equitySign lenient \<and> \<not> openEquity lenient) \<and> (mercySign punitive \<and> \<not> openMercy punitive) \<and> \<not> (\<forall>w. openMercy w \<longleftrightarrow> openEquity w)"
proof -
 have first: "equitySign lenient \<and> \<not> openEquity lenient"
  using a_hidden_sign_of_equity_can_satisfy_the_second_schools_universal_claim_without_being_an_open_effect_of_equity[where work=lenient and openMercy=openMercy and openEquity=openEquity and equitySign=equitySign and oneEssence=oneEssence] unity firstCase signs by blast
 have second: "mercySign punitive \<and> \<not> openMercy punitive"
  using a_hidden_sign_of_equity_can_satisfy_the_second_schools_universal_claim_without_being_an_open_effect_of_equity[where work=punitive and openMercy=openEquity and openEquity=openMercy and equitySign=mercySign and oneEssence=oneEssence] unity secondCase signs by blast
 show ?thesis using first second firstCase by blast
qed

lemma the_punishment_classified_as_hidden_judgment_can_prepare_for_conversion_without_being_a_final_adverse_sentence:
  fixes corrected hardened :: "'case"
    and disciplined movedToConversion contempt blinded finallyCondemned :: "'case \<Rightarrow> bool"
  assumes correction: "disciplined corrected \<and> movedToConversion corrected"
    and conversion: "\<forall>c. movedToConversion c \<longrightarrow> \<not> finallyCondemned c"
    and discipline: "disciplined hardened \<and> contempt hardened"
    and obstinacy: "\<forall>c. disciplined c \<longrightarrow> contempt c \<longrightarrow> blinded c"
  shows "(disciplined corrected \<and> \<not> finallyCondemned corrected) \<and> (disciplined hardened \<and> blinded hardened) \<and> \<not> (\<forall>c. disciplined c \<longrightarrow> finallyCondemned c)"
  using assms by blast

lemma the_objection_from_james_excludes_every_abated_penalty_only_if_judgment_without_mercy_excludes_even_relief:
  fixes veryBad withheldHumanMercy judgedWithoutMercy experiencesRelief :: "'person \<Rightarrow> bool"
  assumes caseRestriction: "\<forall>p. veryBad p \<longrightarrow> withheldHumanMercy p"
    and james: "\<forall>p. withheldHumanMercy p \<longrightarrow> judgedWithoutMercy p"
  shows "((\<forall>p. judgedWithoutMercy p \<longrightarrow> \<not> experiencesRelief p) \<longrightarrow> (\<forall>p. veryBad p \<longrightarrow> \<not> experiencesRelief p)) \<and> ((\<exists>p. veryBad p \<and> experiencesRelief p) \<longrightarrow> \<not> (\<forall>p. judgedWithoutMercy p \<longrightarrow> \<not> experiencesRelief p))"
  using assms by metis

lemma the_two_answers_to_james_distinguish_the_unmerciful_recipient_from_the_kind_of_mercy_withheld:
  fixes subject :: "'person"
    and judgmentOf :: "'person \<Rightarrow> 'time"
    and penalty :: "'time \<Rightarrow> nat"
    and desert :: "nat"
    and delivered mercyByRelief trueVerdict :: "'time \<Rightarrow> bool"
    and unmerciful condemnedForLack :: "'person \<Rightarrow> bool"
  assumes lack: "unmerciful subject"
    and firstReading: "\<forall>p. unmerciful p \<longrightarrow> condemnedForLack p"
    and sentence: "condemnedForLack subject \<longrightarrow> trueVerdict (judgmentOf subject)"
    and enduring: "\<forall>t. 0 < penalty t"
    and mitigated: "\<forall>t. penalty t < desert"
    and release: "\<forall>t. delivered t \<longrightarrow> penalty t = 0"
    and leniency: "\<forall>t. penalty t < desert \<longrightarrow> mercyByRelief t"
  shows "(unmerciful subject \<and> condemnedForLack subject) \<and> (trueVerdict (judgmentOf subject) \<and> \<not> delivered (judgmentOf subject) \<and> mercyByRelief (judgmentOf subject)) \<and> \<not> (\<forall>p. unmerciful p \<longrightarrow> \<not> mercyByRelief (judgmentOf p))"
proof -
 have adverse: "condemnedForLack subject" using firstReading lack by simp
 have verdict: "trueVerdict (judgmentOf subject)" using sentence adverse by simp
 note effects = the_truth_of_the_verdict_and_the_absence_of_release_do_not_exclude_mitigating_mercy[where occasion="judgmentOf subject" and penalty=penalty and desert=desert and delivered=delivered and mercyByRelief=mercyByRelief and trueVerdict=trueVerdict, OF enduring mitigated release leniency verdict]
 show ?thesis using effects lack adverse by blast
qed

lemma an_interval_of_reduced_suffering_while_the_verdict_remains_does_not_require_a_reduction_at_every_time:
  fixes relieved other :: "'time"
    and penalty :: "'time \<Rightarrow> nat"
    and desert :: "nat"
    and underVerdict :: "'time \<Rightarrow> bool"
  assumes lessAtInterval: "penalty relieved < desert"
    and unabated: "penalty other = desert"
    and throughout: "\<forall>t. underVerdict t"
    and enduring: "\<forall>t. 0 < penalty t"
  shows "(\<exists>t. underVerdict t \<and> penalty t < desert) \<and> (\<not> (\<forall>t. penalty t < desert)) \<and> (\<not> (\<exists>t. \<not> underVerdict t)) \<and> (\<not> (\<exists>t. penalty t = 0)) \<and> relieved \<noteq> other"
proof -
 have otherNot: "\<not> penalty other < desert" using unabated by simp
 have distinct: "relieved \<noteq> other" using lessAtInterval otherNot by auto
 have neverZero: "\<not> (\<exists>t. penalty t = 0)" using enduring by auto
 show ?thesis using lessAtInterval throughout otherNot neverZero distinct by blast
qed

lemma the_parables_enduring_penalty_leaves_the_identity_of_the_tormentors_open_between_the_two_interlinear_readings:
  fixes historical infernal :: "'reading"
    and roman minister :: "'agent"
    and owner :: "'reading \<Rightarrow> 'agent"
    and punished :: "'reading \<Rightarrow> 'stage \<Rightarrow> bool"
    and delivered :: "'reading \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes distinctAgents: "roman \<noteq> minister"
    and first: "owner historical = roman"
    and second: "owner infernal = minister"
    and delivery: "\<forall>r. delivered r (owner r)"
    and endures: "\<forall>r t. punished r t"
  shows "(delivered historical roman \<and> delivered infernal minister) \<and> (historical \<noteq> infernal \<and> (\<forall>t. punished historical t \<longleftrightarrow> punished infernal t)) \<and> \<not> (\<forall>r. (\<forall>t. punished r t) \<longrightarrow> owner r = minister)"
  using assms by metis

lemma the_two_reported_modes_of_punishment_keep_divine_power_in_common_while_differing_about_a_created_minister:
  fixes fallen human :: "'recipient"
    and agent :: "'minister"
    and divine :: "'recipient \<Rightarrow> bool"
    and mediates :: "'minister \<Rightarrow> 'recipient \<Rightarrow> bool"
    and immediate :: "'recipient \<Rightarrow> bool"
  assumes work: "divine fallen \<and> divine human"
    and direct: "\<forall>x. immediate x \<longleftrightarrow> (divine x \<and> \<not> (\<exists>m. mediates m x))"
    and demonCase: "\<not> (\<exists>m. mediates m fallen)"
  shows "immediate fallen \<and> ((\<forall>x y. immediate x \<longrightarrow> divine y \<longrightarrow> immediate y) \<longrightarrow> \<not> (\<exists>m. mediates m human)) \<and> (mediates agent human \<longrightarrow> (divine human \<and> \<not> immediate human) \<and> \<not> (\<forall>x y. immediate x \<longrightarrow> divine y \<longrightarrow> immediate y))"
  using assms by metis

lemma the_end_of_the_three_present_peer_offices_excludes_their_persistence_even_on_the_reading_that_retains_a_cross_order_ministry:
  fixes demon human :: "'person"
    and present final :: "'stage"
    and kind :: "'person \<Rightarrow> 'order"
    and governs :: "'stage \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes instances: "\<forall>k. \<exists>x y. kind x = k \<and> kind y = k \<and> governs present x y"
    and strict: "\<forall>x. \<not> governs present x x"
    and peerEnd: "\<forall>x y. kind x = kind y \<longrightarrow> \<not> governs final x y"
    and office: "governs final demon human"
  shows "(\<forall>k. \<exists>x y. kind x = k \<and> kind y = k \<and> x \<noteq> y \<and> governs present x y \<and> \<not> governs final x y) \<and> kind demon \<noteq> kind human \<and> (\<not> (\<forall>x y. governs present x y \<longrightarrow> governs final x y) \<and> \<not> (\<forall>x y. \<not> governs final x y))"
proof -
 note before = the_three_present_orders_attest_distinct_superiors_and_subjects_without_perpetuating_any_case_of_peer_rule[where present=present and final=final and kind=kind and governs=governs, OF instances strict peerEnd]
 show ?thesis using before office by blast
qed

lemma a_seat_facing_the_place_of_ascent_can_be_near_the_named_valley_without_standing_on_its_floor:
  fixes seat floor summit :: "'place"
    and aerial :: "'place \<Rightarrow> bool"
    and faces inVicinity :: "'place \<Rightarrow> 'place \<Rightarrow> bool"
  assumes above: "aerial seat"
    and ground: "\<not> aerial floor"
    and opposite: "faces seat summit"
    and beside: "inVicinity floor summit"
    and region: "\<forall>x y. faces x y \<longrightarrow> inVicinity x y"
  shows "(inVicinity seat summit \<and> inVicinity floor summit \<and> seat \<noteq> floor) \<and> \<not> (\<forall>x y. inVicinity x summit \<longrightarrow> inVicinity y summit \<longrightarrow> x = y)"
proof -
  note separate = a_judgment_seat_in_the_air_excludes_its_placement_on_the_floor_of_the_valley[where seat=seat and valleyFloor=floor and aerial=aerial, OF above ground]
  have nearby: "inVicinity seat summit" using region opposite by blast
  show ?thesis using separate nearby beside by blast
qed

lemma the_valley_as_condemnation_and_the_meeting_in_the_clouds_distinguish_two_outcomes_of_the_common_summons:
  fixes just unjust :: "'person"
    and hears rises toLife descends meets :: "'person \<Rightarrow> bool"
  assumes call: "\<forall>p. hears p"
    and power: "\<forall>p. hears p \<longrightarrow> rises p"
    and life: "toLife just"
    and judicial: "\<not> toLife unjust"
    and lower: "\<forall>p. rises p \<longrightarrow> \<not> toLife p \<longrightarrow> descends p"
    and higher: "\<forall>p. rises p \<longrightarrow> toLife p \<longrightarrow> meets p \<and> \<not> descends p"
  shows "(rises just \<and> meets just \<and> \<not> descends just) \<and> (rises unjust \<and> descends unjust) \<and> \<not> (\<forall>p. rises p \<longrightarrow> descends p)"
proof -
  note ends = the_voice_that_raises_everyone_does_not_assign_everyone_the_same_end[where just=just and unjust=unjust and hears=hears and rises=rises and toLife=toLife, OF call power life judicial]
  have both: "rises just" "rises unjust" using ends by blast+
  show ?thesis using both higher life lower judicial by blast
qed

lemma the_sign_announcing_the_judges_arrival_and_its_identification_as_the_cross_rest_on_distinct_testimonies:
  fixes bare gloss :: "'reading"
    and cross other :: "'sign"
    and token :: "'reading \<Rightarrow> 'sign"
    and appears heralded :: "'reading \<Rightarrow> bool"
    and announcedBy :: "'sign \<Rightarrow> bool"
  assumes gospel: "appears bare \<and> appears gloss"
    and bareCase: "token bare = other"
    and difference: "other \<noteq> cross"
    and identified: "token gloss = cross"
    and standard: "announcedBy cross"
    and royal: "\<forall>r. appears r \<longrightarrow> announcedBy (token r) \<longrightarrow> heralded r"
  shows "(appears gloss \<and> token gloss = cross \<and> heralded gloss) \<and> \<not> (\<forall>r. appears r \<longrightarrow> token r = cross)"
  using assms by metis

end
