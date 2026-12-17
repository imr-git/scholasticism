theory Lombard_Voluntary_Generation_Arguments
  imports Lombard_Essence_And_Origin_Arguments
begin

lemma an_acquired_will_to_beget_would_require_mutability:
  fixes wills :: "'time \<Rightarrow> bool"
    and former latter :: "'time"
  assumes immutable: "\<forall>t u. wills t \<longleftrightarrow> wills u"
  shows "\<not> (\<not> wills former \<and> wills latter)"
  using assms by metis

lemma the_counterquestion_rejects_voluntary_constitution_of_deity:
  fixes deity :: "'fact"
    and willinglyHeld producedByChoice :: "'fact \<Rightarrow> bool"
  assumes unreluctant: "willinglyHeld deity"
    and underived: "\<not> producedByChoice deity"
  shows "\<not> (\<forall>f. willinglyHeld f \<longrightarrow> producedByChoice f)"
  using assms by metis

lemma rational_willing_cannot_precede_the_wisdom_it_already_presupposes:
  fixes hasWisdom rationallyWills :: "'moment \<Rightarrow> bool"
    and priorWill needCompulsion :: "bool"
  assumes reason: "\<forall>t. rationallyWills t \<longrightarrow> hasWisdom t"
    and priority: "priorWill \<longrightarrow> (\<exists>t. rationallyWills t \<and> \<not> hasWisdom t)"
    and divine: "\<not> needCompulsion"
  shows "\<not> priorWill \<and> \<not> needCompulsion"
using assms by auto

lemma the_acquisition_of_an_intention_in_a_human_yields_no_instance_of_an_acquired_divine_intention:
  fixes old now :: "'time"
    and human divine :: "'time \<Rightarrow> bool"
  assumes history: "\<not> human old \<and> human now"
    and fixed: "\<forall>t s. divine t \<longleftrightarrow> divine s"
  shows "(\<exists>t s. \<not> human t \<and> human s) \<and> \<not> (\<not> divine old \<and> divine now) \<and> \<not> (\<forall>t. divine t \<longleftrightarrow> human t)"
proof -
 note fixedCase = an_acquired_will_to_beget_would_require_mutability[where wills=divine and former=old and latter=now, OF fixed]
 show ?thesis using fixedCase history by blast
qed

lemma the_two_horns_of_the_counterquestion_exclude_divine_misery_and_voluntary_self_constitution_on_separate_grounds:
  fixes deity :: "'fact"
    and willing reluctant caused :: "'fact \<Rightarrow> bool"
    and misery :: "bool"
  assumes positive: "willing deity"
    and noOrigin: "\<not> caused deity"
    and refusal: "reluctant deity \<longrightarrow> misery"
    and blessed: "\<not> misery"
  shows "(\<not> reluctant deity \<and> willing deity) \<and> \<not> (\<forall>f. willing f \<longrightarrow> caused f)"
proof -
 note limited = the_counterquestion_rejects_voluntary_constitution_of_deity[where deity=deity and willinglyHeld=willing and producedByChoice=caused, OF positive noOrigin]
 show ?thesis using limited positive refusal blessed by blast
qed

lemma the_common_reality_of_knowledge_and_will_does_not_force_identical_ranges_for_foreknowledge_and_predestination:
  fixes knowledge will :: "'reality"
    and fault :: "'object"
    and knows approves foreknows destines good :: "'object \<Rightarrow> bool"
  assumes unity: "knowledge = will"
    and known: "knows fault \<and> foreknows fault"
    and defect: "\<not> good fault"
    and limits: "(\<forall>x. approves x \<longrightarrow> good x) \<and> (\<forall>x. destines x \<longrightarrow> good x)"
  shows "knowledge = will \<and> (\<exists>x. knows x \<and> \<not> approves x) \<and> (\<exists>x. foreknows x \<and> \<not> destines x)"
proof -
 note first = knowledge_and_will_have_distinct_object_ranges[where evil=fault and knows=knows and wills=approves and good=good]
 note second = knowledge_and_will_have_distinct_object_ranges[where evil=fault and knows=foreknows and wills=destines and good=good]
 show ?thesis using first second unity known defect limits by blast
qed

lemma the_natural_and_voluntary_explanations_are_not_interchangeable_simply_because_divine_nature_and_will_are_one:
  fixes nature will :: "'reality"
    and whatGodIs :: "'reality \<Rightarrow> bool"
    and deityFromDecision :: "'reality \<Rightarrow> bool"
  assumes one: "nature = will"
    and natural: "whatGodIs nature"
    and underived: "\<not> deityFromDecision will"
  shows "(whatGodIs will \<and> \<not> deityFromDecision nature) \<and> \<not> (\<forall>x. whatGodIs x \<longrightarrow> deityFromDecision x)"
using assms by auto

lemma the_father_can_be_willing_powerful_good_and_wise_in_begetting_without_being_willing_before_he_is_god:
  fixes now :: "'time"
    and isGod willing powerful good wise begets :: "'time \<Rightarrow> bool"
    and priorChoice :: "bool"
  assumes birth: "begets now"
    and presence: "\<forall>t. begets t \<longrightarrow> isGod t"
    and simple: "\<forall>t. isGod t \<longrightarrow> willing t \<and> powerful t \<and> good t \<and> wise t"
    and neverBefore: "\<forall>t. isGod t"
    and priority: "priorChoice \<longrightarrow> (\<exists>t. willing t \<and> \<not> isGod t)"
  shows "(willing now \<and> powerful now \<and> good now \<and> wise now) \<and> \<not> priorChoice"
using assms by auto

lemma jeromes_contrast_between_the_son_and_those_predestined_for_adoption_does_not_put_a_decree_before_natural_sonship:
  fixes earlier later :: "'time"
    and sonPresent generates wills adopted :: "'time \<Rightarrow> bool"
    and priorDecree :: "bool"
  assumes alwaysSon: "\<forall>t. sonPresent t"
    and voluntary: "\<forall>t. generates t \<longrightarrow> wills t"
    and earlierWill: "priorDecree \<longrightarrow> (\<exists>t. wills t \<and> \<not> sonPresent t)"
    and history: "\<not> adopted earlier \<and> adopted later"
  shows "((\<forall>t. generates t \<longrightarrow> wills t) \<and> \<not> priorDecree) \<and> (\<exists>t s. \<not> adopted t \<and> adopted s) \<and> \<not> (\<forall>t. adopted t \<longleftrightarrow> sonPresent t)"
proof -
 note natural = willing_is_present_without_deliberative_priority[where wills=wills and existsSon=sonPresent and generates=generates and priorDecree=priorDecree, OF alwaysSon voluntary earlierWill]
 show ?thesis using natural history alwaysSon by blast
qed

lemma the_confessions_about_counsel_and_unwillingness_do_not_make_the_son_a_work_created_by_a_decision:
  fixes son :: "'being"
    and createdByChoice byNature :: "'being \<Rightarrow> bool"
    and unwilling coerced unwillingByNecessity voluntary :: "bool"
  assumes birth: "byNature son"
    and distinction: "byNature son \<longrightarrow> \<not> createdByChoice son"
    and free: "voluntary \<and> \<not> unwilling"
    and coercion: "(coerced \<longrightarrow> unwilling) \<and> (unwillingByNecessity \<longrightarrow> unwilling)"
  shows "(voluntary \<and> byNature son \<and> \<not> createdByChoice son) \<and> \<not> coerced \<and> \<not> unwillingByNecessity"
using assms by auto

lemma one_will_for_the_three_follows_from_the_common_essence_without_supplying_an_earlier_act_of_choice:
  fixes father son spirit :: "'person"
    and nature will :: "'person \<Rightarrow> 'reality"
  assumes common: "nature father = nature son \<and> nature son = nature spirit"
    and simple: "\<forall>p. will p = nature p"
  shows "(will father = will son \<and> will son = will spirit) \<and> will father = will spirit"
using assms by auto

end
