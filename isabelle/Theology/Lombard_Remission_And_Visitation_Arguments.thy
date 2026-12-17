theory Lombard_Remission_And_Visitation_Arguments
  imports Lombard_Ancestral_Disorder_Arguments
begin

lemma release_of_liability_and_a_weakened_inclination_do_not_require_extinction:
  fixes before after :: "'state"
    and strength :: "'state \<Rightarrow> nat"
    and liable :: "'state \<Rightarrow> bool"
  assumes mitigation: "strength after < strength before"
    and remains: "0 < strength after"
    and release: "\<not> liable after"
  shows "strength after \<noteq> 0 \<and> \<not> liable after \<and> after \<noteq> before"
using assms by auto

lemma the_childs_own_act_cannot_explain_a_fault_held_to_precede_every_personal_act:
  fixes child :: "'person"
    and ownConsent actual inherited :: "'person \<Rightarrow> bool"
  assumes prior: "inherited child"
    and noAct: "\<not> actual child"
    and motion: "\<forall>p. ownConsent p \<longrightarrow> actual p"
  shows "\<not> ownConsent child \<and> \<not> (\<forall>p. inherited p \<longrightarrow> ownConsent p)"
  using assms by metis

lemma a_defect_in_the_soul_presupposes_an_existing_good_subject:
  fixes soul :: "'being"
    and good defective :: "'being \<Rightarrow> bool"
  assumes defect: "defective soul"
    and privation: "\<forall>x. defective x \<longrightarrow> good x"
  shows "good soul \<and> \<not> (\<forall>x. defective x \<longrightarrow> \<not> good x)"
  using assms by metis

lemma equality_of_outcome_in_the_infant_cases_does_not_imply_equal_natural_gifts:
  fixes one two :: "'child"
    and talent :: "'child \<Rightarrow> 'gift"
    and outcome :: "'child \<Rightarrow> 'outcome"
  assumes natural: "talent one \<noteq> talent two"
    and same: "outcome one = outcome two"
  shows "\<not> (\<forall>x y. outcome x = outcome y \<longrightarrow> talent x = talent y)"
  using assms by metis

lemma several_characterizations_of_one_transgression_do_not_require_several_transgressors:
  fixes act :: "'deed"
    and adam :: "'person"
    and pride theft :: "'fault"
    and agent :: "'deed \<Rightarrow> 'person"
    and described :: "'deed \<Rightarrow> 'fault \<Rightarrow> bool"
  assumes origin: "agent act = adam"
    and first: "described act pride"
    and second: "described act theft"
    and distinct: "pride \<noteq> theft"
  shows "\<exists>d. agent d = adam \<and> (\<exists>x y. x \<noteq> y \<and> described d x \<and> described d y)"
  using assms by metis

lemma a_wider_historical_effect_does_not_prove_the_greater_gravity_of_every_aspect:
  fixes adamic other :: "'sin"
    and reach severity :: "'sin \<Rightarrow> nat"
  assumes wider: "reach other < reach adamic"
    and graver: "severity adamic < severity other"
  shows "\<not> (\<forall>x y. reach x < reach y \<longrightarrow> severity x \<le> severity y)"
using assms by (meson leD)

lemma the_exodus_qualification_reconciles_parental_visitation_with_personal_responsibility:
  fixes child :: "'person"
    and descends hates visited personallyLiable :: "'person \<Rightarrow> bool"
  assumes birth: "descends child"
    and refuses: "\<not> hates child"
    and qualification: "\<forall>p. visited p \<longrightarrow> hates p"
    and personal: "\<forall>p. hates p \<longrightarrow> personallyLiable p"
  shows "(\<forall>p. visited p \<longrightarrow> personallyLiable p) \<and> \<not> (\<forall>p. descends p \<longrightarrow> visited p)"
  using assms by metis

lemma two_sources_of_a_transmitted_defect_do_not_by_their_number_determine_its_severity:
  fixes parent contribution child :: "nat"
  assumes noGreater: "contribution \<le> parent"
    and overlap: "child = max parent contribution"
  shows "child = parent"
  using noGreater overlap by simp

lemma the_lightest_penalty_excludes_an_additional_charge_that_would_exceed_it:
  fixes infant forOriginal :: "nat"
    and chargedWithParentalDeeds :: "bool"
  assumes minimum: "infant \<le> forOriginal"
    and additional: "chargedWithParentalDeeds \<longrightarrow> forOriginal < infant"
  shows "\<not> chargedWithParentalDeeds"
  using assms by linarith

lemma grammatical_number_alone_does_not_determine_the_number_of_things_signified:
  fixes serpent gods :: "'utterance"
    and first second calf :: "'referent"
    and plural :: "'utterance \<Rightarrow> bool"
    and refers :: "'utterance \<Rightarrow> 'referent \<Rightarrow> bool"
  assumes singular: "\<not> plural serpent"
    and snakeOne: "refers serpent first"
    and snakeTwo: "refers serpent second"
    and several: "first \<noteq> second"
    and pluralForm: "plural gods"
    and calfAlone: "\<forall>x. refers gods x \<longleftrightarrow> x = calf"
  shows "\<not> (\<forall>u x y. \<not> plural u \<longrightarrow> refers u x \<longrightarrow> refers u y \<longrightarrow> x = y) \<and> \<not> (\<forall>u. plural u \<longrightarrow> (\<exists>x y. refers u x \<and> refers u y \<and> x \<noteq> y))"
  using assms by metis

lemma the_fourth_generation_in_the_moral_reading_need_not_designate_a_fourth_person:
  fixes person :: "'agent"
    and suggestion consent execution boasting :: "'stage"
    and ofAgent :: "'stage \<Rightarrow> 'agent"
    and place :: "'stage \<Rightarrow> nat"
  assumes one: "ofAgent suggestion = person \<and> ofAgent consent = person \<and> ofAgent execution = person \<and> ofAgent boasting = person"
    and initial: "place suggestion = 1"
    and last: "place boasting = 4"
  shows "ofAgent suggestion = ofAgent boasting \<and> suggestion \<noteq> boasting \<and> (\<exists>a b. ofAgent a = ofAgent b \<and> place a \<noteq> place b)"
proof -
  have same: "ofAgent suggestion = ofAgent boasting" using one by simp
  have apart: "place suggestion \<noteq> place boasting" using initial last by simp
  show ?thesis using same apart by blast
qed

lemma continuing_to_create_a_human_nature_does_not_make_its_acquired_fault_part_of_the_original_institution:
  fixes soulBodyUnion fault :: "'feature"
    and instituted continued disordered :: "'feature \<Rightarrow> bool"
  assumes constitution: "instituted soulBodyUnion"
    and preserves: "\<forall>x. instituted x \<longrightarrow> continued x"
    and originalGood: "\<forall>x. instituted x \<longrightarrow> \<not> disordered x"
    and later: "disordered fault"
  shows "continued soulBodyUnion \<and> \<not> instituted fault \<and> soulBodyUnion \<noteq> fault"
  using assms by metis

lemma a_plurality_of_fault_descriptions_is_compatible_with_the_attribution_of_the_act_to_adam_alone:
  fixes act :: "'deed"
    and adam other :: "'person"
    and pride theft :: "'fault"
    and agent :: "'deed \<Rightarrow> 'person"
    and described :: "'deed \<Rightarrow> 'fault \<Rightarrow> bool"
  assumes origin: "agent act = adam"
    and first: "described act pride"
    and second: "described act theft"
    and different: "pride \<noteq> theft"
    and another: "other \<noteq> adam"
  shows "\<exists>charged::'person \<Rightarrow> bool. charged adam \<and> \<not> charged other \<and> (\<forall>p. charged p \<longrightarrow> p = adam) \<and> (\<exists>d. charged (agent d) \<and> (\<exists>x y. x \<noteq> y \<and> described d x \<and> described d y))"
proof -
  obtain d where source: "agent d = adam" and aspects: "\<exists>x y. x \<noteq> y \<and> described d x \<and> described d y"
    using several_characterizations_of_one_transgression_do_not_require_several_transgressors[where act=act and adam=adam and pride=pride and theft=theft and agent=agent and described=described, OF origin first second different] by blast
  show ?thesis
    by (rule exI[where x="\<lambda>p. p = adam"]) (use source aspects another in blast)
qed

lemma the_near_generation_limit_and_unbounded_accumulation_agree_at_four_and_diverge_at_five:
  shows "\<exists>(unbounded :: nat \<Rightarrow> bool) (limited :: nat \<Rightarrow> bool).
    (\<forall>n. unbounded n \<longleftrightarrow> 0 < n) \<and>
    (\<forall>n. limited n \<longleftrightarrow> 0 < n \<and> n \<le> 4) \<and>
    (\<forall>n. 0 < n \<longrightarrow> n \<le> 4 \<longrightarrow> unbounded n \<and> limited n) \<and>
    (unbounded 5 \<and> \<not> limited 5)"
  by (rule exI[where x="\<lambda>n. 0 < n"], rule exI[where x="\<lambda>n. 0 < n \<and> n \<le> 4"]) simp

lemma two_elements_of_baptism_alone_do_not_determine_two_distinct_subjects_of_purification:
  fixes water spirit :: "'element"
    and flesh soul :: "'subject"
  assumes elements: "water \<noteq> spirit"
    and subjects: "flesh \<noteq> soul"
  shows "(\<exists>assigns::'element \<Rightarrow> 'subject. assigns water = flesh \<and> assigns spirit = soul \<and> assigns water \<noteq> assigns spirit) \<and> (\<exists>assigns::'element \<Rightarrow> 'subject. assigns water = soul \<and> assigns spirit = soul \<and> \<not> (\<exists>x. assigns x = flesh))"
proof -
 have two: "\<exists>assigns. assigns water = flesh \<and> assigns spirit = soul \<and> assigns water \<noteq> assigns spirit"
    by (rule exI[where x="\<lambda>x. if x = water then flesh else soul"]; use elements subjects in auto)
 have one: "\<exists>assigns. assigns water = soul \<and> assigns spirit = soul \<and> \<not> (\<exists>x. assigns x = flesh)"
    by (rule exI[where x="\<lambda>_. soul"]; use subjects in auto)
 show ?thesis using two one by blast
qed

lemma a_strict_increase_in_each_generation_is_an_extra_premise_and_need_not_increase_the_souls_defect:
  fixes fleshDegree :: "nat \<Rightarrow> nat"
    and parentDegree :: "nat"
  assumes objection: "\<forall>n. fleshDegree n < fleshDegree (n + 1)"
    and positive: "0 < parentDegree"
  shows "(\<forall>n. fleshDegree 0 + n \<le> fleshDegree n) \<and> (max parentDegree parentDegree = parentDegree \<and> 0 < parentDegree) \<and> (\<exists>soulDegree::nat \<Rightarrow> nat. \<forall>n. fleshDegree n < fleshDegree (n + 1) \<and> soulDegree (n + 1) = soulDegree n)"
proof -
 have lower: "fleshDegree 0 + n \<le> fleshDegree n" for n
 proof (induction n)
   case 0 then show ?case by simp
 next
   case (Suc n)
   have inc: "fleshDegree n < fleshDegree (Suc n)" using objection[rule_format, of n] by simp
   show ?case using Suc.IH inc by arith
 qed
 have overlap: "max parentDegree parentDegree = parentDegree"
   by (rule two_sources_of_a_transmitted_defect_do_not_by_their_number_determine_its_severity[where parent=parentDegree and contribution=parentDegree and child="max parentDegree parentDegree"]; simp)
 have stable: "\<exists>soulDegree::nat \<Rightarrow> nat. \<forall>n. fleshDegree n < fleshDegree (n + 1) \<and> soulDegree (n + 1) = soulDegree n"
   by (rule exI[where x="\<lambda>_. 0"]; use objection in simp)
 show ?thesis using lower overlap positive stable by blast
qed

lemma lombards_consistency_test_distinguishes_reporting_ancestral_charges_from_affirming_them:
  fixes ancestralThesis :: "'claim"
    and discusses affirms :: "'claim \<Rightarrow> bool"
    and infant forOriginal :: "nat"
    and charged :: "bool"
  assumes reported: "discusses ancestralThesis"
    and consistency: "affirms ancestralThesis \<longrightarrow> charged"
    and minimum: "infant \<le> forOriginal"
    and surcharge: "charged \<longrightarrow> forOriginal < infant"
  shows "(discusses ancestralThesis \<and> \<not> affirms ancestralThesis) \<and> \<not> (\<forall>x. discusses x \<longrightarrow> affirms x) \<and> \<not> charged"
proof -
 have no_charge: "\<not> charged"
   by (rule the_lightest_penalty_excludes_an_additional_charge_that_would_exceed_it[where infant=infant and forOriginal=forOriginal and chargedWithParentalDeeds=charged, OF minimum surcharge])
 show ?thesis using no_charge reported consistency by blast
qed

lemma where_original_fault_alone_is_charged_the_loss_of_vision_excludes_material_fire_and_remorse:
  fixes child :: "'person"
    and loss fire remorse :: "'penalty"
    and ownConsent actual inherited :: "'person \<Rightarrow> bool"
    and imposed :: "'person \<Rightarrow> 'penalty \<Rightarrow> bool"
    and perpetual :: "'penalty \<Rightarrow> bool"
  assumes inheritedFault: "inherited child"
    and noOwnAct: "\<not> actual child"
    and action: "\<forall>p. ownConsent p \<longrightarrow> actual p"
    and lossImposed: "imposed child loss"
    and enduring: "perpetual loss"
    and alone: "\<forall>mode. imposed child mode \<longrightarrow> mode = loss \<or> actual child"
    and fireSeparate: "fire \<noteq> loss"
    and remorseSeparate: "remorse \<noteq> loss"
  shows "\<not> ownConsent child \<and> (\<forall>mode. imposed child mode \<longleftrightarrow> mode = loss) \<and> (\<exists>mode. imposed child mode \<and> perpetual mode) \<and> \<not> imposed child fire \<and> \<not> imposed child remorse"
proof -
 have no_consent: "\<not> ownConsent child"
 proof -
  have excluded: "\<not> ownConsent child \<and> \<not> (\<forall>p. inherited p \<longrightarrow> ownConsent p)"
    by (rule the_childs_own_act_cannot_explain_a_fault_held_to_precede_every_personal_act[where child=child and ownConsent=ownConsent and actual=actual and inherited=inherited, OF inheritedFault noOwnAct action])
  then show ?thesis by blast
 qed
 show ?thesis using no_consent noOwnAct lossImposed enduring alone fireSeparate remorseSeparate by metis
qed

lemma the_resistance_of_desire_arising_as_a_penalty_cannot_excuse_the_original_breach_that_precedes_it:
  fixes breach later :: "'occasion"
    and resists easy excusedByResistance :: "'occasion \<Rightarrow> bool"
  assumes before: "\<not> resists breach"
    and afterwards: "resists later"
    and command: "easy breach"
    and excuse: "\<forall>t. excusedByResistance t \<longrightarrow> resists t"
  shows "(easy breach \<and> \<not> excusedByResistance breach) \<and> breach \<noteq> later \<and> \<not> (\<forall>t. resists later \<longrightarrow> excusedByResistance t)"
  using assms by metis

lemma release_of_the_first_parents_from_final_punishment_does_not_entail_immediate_return_or_exemption_from_death:
  fixes parent reconciled :: "'person"
    and forgiven deliveredFromFinal restoredInLife exemptFromDeath undergoesDeath :: "'person \<Rightarrow> bool"
  assumes pardon: "forgiven parent"
    and redemption: "deliveredFromFinal parent"
    and exile: "\<not> restoredInLife parent"
    and remission: "forgiven reconciled"
    and mortality: "undergoesDeath reconciled"
    and exemption: "\<forall>p. exemptFromDeath p \<longrightarrow> \<not> undergoesDeath p"
  shows "(forgiven parent \<and> deliveredFromFinal parent \<and> \<not> restoredInLife parent) \<and> (forgiven reconciled \<and> \<not> exemptFromDeath reconciled) \<and> \<not> (\<forall>p. forgiven p \<longrightarrow> restoredInLife p \<and> exemptFromDeath p)"
  using assms by metis

lemma adams_transmitted_injury_is_widespread_even_though_the_original_transgressor_can_receive_pardon:
  fixes original later :: "'fault"
    and adam :: "'person"
    and reach severity :: "'fault \<Rightarrow> nat"
    and committed :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
    and pardoned :: "'person \<Rightarrow> bool"
  assumes range: "reach later < reach original"
    and greaterPenalty: "severity original < severity later"
    and authorship: "committed adam original"
    and conversion: "pardoned adam"
  shows "(committed adam original \<and> pardoned adam) \<and> \<not> (\<forall>x y. reach x < reach y \<longrightarrow> severity x \<le> severity y) \<and> \<not> (\<forall>p. committed p original \<longrightarrow> \<not> pardoned p)"
proof -
 have contrast: "\<not> (\<forall>x y. reach x < reach y \<longrightarrow> severity x \<le> severity y)"
   by (rule a_wider_historical_effect_does_not_prove_the_greater_gravity_of_every_aspect[where adamic=original and other=later and reach=reach and severity=severity, OF range greaterPenalty])
 show ?thesis using contrast authorship conversion by blast
qed

lemma the_generations_named_as_witnesses_to_parental_example_do_not_fix_the_limit_of_personal_guilt_by_imitation:
  fixes innocent distant :: "'person"
    and parentSinned hatesGod visited imitatesEvil culpable :: "'person \<Rightarrow> bool"
    and degree :: "'person \<Rightarrow> nat"
  assumes descent: "parentSinned innocent"
    and upright: "\<not> hatesGod innocent"
    and visitation: "\<forall>p. visited p \<longrightarrow> hatesGod p"
    and imitation: "imitatesEvil distant"
    and distantDegree: "4 < degree distant"
    and responsibility: "\<forall>p. imitatesEvil p \<longrightarrow> culpable p"
  shows "(parentSinned innocent \<and> \<not> visited innocent) \<and> (culpable distant \<and> 4 < degree distant) \<and> \<not> (\<forall>p. culpable p \<longrightarrow> degree p \<le> 4)"
proof -
 have spared: "parentSinned innocent \<and> \<not> visited innocent"
   by (rule visited_parental_fault_requires_the_childs_own_imitation[where child=innocent and parentSinned=parentSinned and hatesGod=hatesGod and visitedForImitation=visited, OF descent upright visitation])
 have liable: "culpable distant" using responsibility imitation by blast
 show ?thesis using spared liable distantDegree by auto
qed

lemma different_persons_in_the_narrative_of_ham_and_canaan_need_not_be_different_agents_in_its_moral_interpretation:
  fixes ham canaan subject :: "'person"
    and impulse consent doing boasting :: "'stage"
    and agentOf :: "'stage \<Rightarrow> 'person"
    and place :: "'stage \<Rightarrow> nat"
    and mocks namedInSentence :: "'person \<Rightarrow> bool"
  assumes narrative: "mocks ham \<and> namedInSentence canaan"
    and distinctPeople: "ham \<noteq> canaan"
    and one: "agentOf impulse = subject \<and> agentOf consent = subject \<and> agentOf doing = subject \<and> agentOf boasting = subject"
    and initial: "place impulse = 1"
    and last: "place boasting = 4"
  shows "(mocks ham \<and> namedInSentence canaan \<and> ham \<noteq> canaan) \<and> (agentOf impulse = agentOf boasting \<and> impulse \<noteq> boasting) \<and> \<not> (\<forall>x y. place x \<noteq> place y \<longrightarrow> agentOf x \<noteq> agentOf y)"
proof -
 have reading: "agentOf impulse = agentOf boasting \<and> impulse \<noteq> boasting \<and> (\<exists>a b. agentOf a = agentOf b \<and> place a \<noteq> place b)"
   by (rule the_fourth_generation_in_the_moral_reading_need_not_designate_a_fourth_person[where person=subject and suggestion=impulse and consent=consent and execution=doing and boasting=boasting and ofAgent=agentOf and place=place, OF one initial last])
 show ?thesis using reading narrative distinctPeople by blast
qed

lemma the_first_impulse_and_willingly_prolonged_delight_are_distinct_even_where_neither_includes_a_plan_of_action:
  fixes first retained :: "'act"
    and initialImpulse lingers plan grave :: "'act \<Rightarrow> bool"
  assumes beginning: "initialImpulse first"
    and incipient: "\<forall>x. initialImpulse x \<longrightarrow> \<not> grave x"
    and noPlanFirst: "\<not> plan first"
    and dwelling: "lingers retained"
    and noPlanRetained: "\<not> plan retained"
    and chosenDelight: "\<forall>x. lingers x \<longrightarrow> grave x"
  shows "(\<not> plan first \<and> \<not> grave first) \<and> (\<not> plan retained \<and> grave retained) \<and> first \<noteq> retained \<and> \<not> (\<forall>x. grave x \<longrightarrow> plan x)"
proof -
 have earlier: "grave retained \<and> \<not> (\<forall>x. grave x \<longrightarrow> plan x)"
   by (rule prolonged_delight_can_be_grave_without_a_plan_for_external_execution[where indulgence=retained and lingers=lingers and plan=plan and grave=grave, OF dwelling noPlanRetained chosenDelight])
 show ?thesis using earlier beginning incipient noPlanFirst noPlanRetained by metis
qed

lemma a_mitigated_inclination_can_remain_penal_after_baptism_while_ceasing_to_be_imputed_as_fault:
  fixes before after :: "'state"
    and strength :: "'state \<Rightarrow> nat"
    and liable penal faultImputed :: "'state \<Rightarrow> bool"
  assumes mitigation: "strength after < strength before"
    and remains: "0 < strength after"
    and release: "\<not> liable after"
    and former: "liable before"
    and survivingBurden: "\<forall>t. strength t \<noteq> 0 \<longrightarrow> penal t"
    and imputation: "\<forall>t. faultImputed t \<longleftrightarrow> liable t"
  shows "(penal before \<and> faultImputed before) \<and> (penal after \<and> \<not> faultImputed after) \<and> \<not> (\<forall>t. penal t \<longrightarrow> faultImputed t)"
proof -
 note earlier = release_of_liability_and_a_weakened_inclination_do_not_require_extinction[where before=before and after=after and strength=strength and liable=liable, OF mitigation remains release]
 have positive: "strength before \<noteq> 0" using mitigation by linarith
 show ?thesis using earlier positive imputation survivingBurden former by blast
qed

lemma a_penalty_can_be_attributed_to_god_without_attributing_the_fault_under_which_it_originated_to_god:
  fixes penalty fault :: "'aspect"
    and god human devil :: "'agent"
    and source :: "'aspect \<Rightarrow> 'agent"
  assumes penal: "source penalty = god"
    and culpable: "source fault = human \<or> source fault = devil"
    and notHuman: "god \<noteq> human"
    and notDevil: "god \<noteq> devil"
  shows "source fault \<noteq> god \<and> penalty \<noteq> fault \<and> \<not> (\<forall>a. source a = source penalty) \<and> (source fault = human \<or> source fault = devil)"
  using assms by metis

lemma the_completed_offense_and_the_remaining_inclination_separate_continuance_of_an_act_from_continuance_of_its_liability:
  fixes deed inclination :: "'case"
    and active liable :: "'case \<Rightarrow> bool"
  assumes ended: "\<not> active deed"
    and unforgiven: "liable deed"
    and continues: "active inclination"
    and forgiven: "\<not> liable inclination"
  shows "deed \<noteq> inclination \<and> (\<exists>x. liable x \<and> \<not> active x) \<and> (\<exists>x. active x \<and> \<not> liable x) \<and> \<not> (\<forall>x. active x \<longrightarrow> liable x) \<and> \<not> (\<forall>x. liable x \<longrightarrow> active x)"
  using assms by metis

lemma the_injunction_to_seek_forgiveness_for_past_offenses_adds_something_to_the_injunction_not_to_repeat_them:
  fixes penitent :: "'person"
    and ceased previouslyOffended liable forgiven shouldAsk :: "'person \<Rightarrow> bool"
  assumes abstains: "ceased penitent"
    and past: "previouslyOffended penitent"
    and pending: "\<not> forgiven penitent"
    and untilPardon: "\<forall>p. previouslyOffended p \<longrightarrow> \<not> forgiven p \<longrightarrow> liable p"
    and petition: "\<forall>p. liable p \<longrightarrow> shouldAsk p"
  shows "(ceased penitent \<and> shouldAsk penitent) \<and> \<not> (\<forall>p. ceased p \<longrightarrow> forgiven p) \<and> \<not> (\<forall>p. ceased p \<longrightarrow> \<not> shouldAsk p)"
  using assms by metis

lemma the_case_of_death_before_baptism_makes_the_objection_to_embodiment_possible_without_supposing_every_child_dies_unbaptized:
  fixes child :: "'child"
    and joined foreseenDiesBeforeBaptism diesBeforeBaptism incursFault receivesJudgment :: "'child \<Rightarrow> bool"
  assumes embodiment: "joined child"
    and foreseen: "foreseenDiesBeforeBaptism child"
    and truth: "\<forall>p. foreseenDiesBeforeBaptism p \<longrightarrow> diesBeforeBaptism p"
    and transmission: "\<forall>p. joined p \<longrightarrow> incursFault p"
    and judgmentRule: "\<forall>p. incursFault p \<longrightarrow> diesBeforeBaptism p \<longrightarrow> receivesJudgment p"
  shows "(incursFault child \<and> diesBeforeBaptism child \<and> receivesJudgment child) \<and> \<not> (\<forall>p. foreseenDiesBeforeBaptism p \<longrightarrow> \<not> joined p)"
  using assms by metis

lemma a_foreseen_fault_in_the_continued_human_order_gives_no_unqualified_obligation_to_abandon_that_order:
  fixes union fault :: "'feature"
    and instituted continued disordered foreseen mustCease :: "'feature \<Rightarrow> bool"
  assumes constitution: "instituted union"
    and preserves: "\<forall>x. instituted x \<longrightarrow> continued x"
    and originalGood: "\<forall>x. instituted x \<longrightarrow> \<not> disordered x"
    and acquired: "disordered fault"
    and foreknowledge: "foreseen fault"
    and fitting: "\<forall>x. instituted x \<longrightarrow> continued x \<longrightarrow> \<not> mustCease x"
  shows "(continued union \<and> \<not> instituted fault \<and> \<not> mustCease union) \<and> \<not> (\<forall>x. foreseen x \<longrightarrow> disordered x \<longrightarrow> mustCease union)"
proof -
 note order = continuing_to_create_a_human_nature_does_not_make_its_acquired_fault_part_of_the_original_institution[where soulBodyUnion=union and fault=fault and instituted=instituted and continued=continued and disordered=disordered, OF constitution preserves originalGood acquired]
 show ?thesis using order fitting constitution foreknowledge acquired by blast
qed

lemma hughs_question_about_placing_the_soul_where_a_defect_will_arise_survives_the_denial_of_creating_the_defect:
  fixes embody :: "'action"
    and createsFault joinsUnderForeseenNecessity passesOriginTest passesBothTests :: "'action \<Rightarrow> bool"
  assumes clean: "\<not> createsFault embody"
    and placement: "joinsUnderForeseenNecessity embody"
    and originCriterion: "\<forall>x. passesOriginTest x \<longleftrightarrow> \<not> createsFault x"
    and bothCriteria: "\<forall>x. passesBothTests x \<longleftrightarrow> (\<not> createsFault x \<and> \<not> joinsUnderForeseenNecessity x)"
  shows "(passesOriginTest embody \<and> \<not> passesBothTests embody) \<and> \<not> (\<forall>x. passesOriginTest x \<longrightarrow> passesBothTests x)"
  using assms by metis

end
