theory Folly_Impairment_And_Voluntary_Attention_Disputed
  imports Degrees_Of_Wisdom_And_The_Work_Of_Peace_Disputed Charity_And_Folly
begin

lemma the_first_objection_distinguishes_two_terms_for_defective_judgment_by_their_alleged_range:
  fixes directContrary :: "'h \<Rightarrow> bool"
    and insipience folly :: "'h"
  assumes "\<forall> x y. directContrary x \<longrightarrow> directContrary y \<longrightarrow> x = y"
    "directContrary insipience"
    "insipience \<noteq> folly"
  shows "\<not> directContrary folly"
  using assms by blast

lemma the_objection_from_becoming_a_fool_requires_the_path_and_the_contrary_to_be_taken_under_the_same_description:
  fixes pathTo opposed :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and folly wisdom :: "'h"
  assumes "pathTo folly wisdom"
    "\<forall> x y. opposed x y \<longrightarrow> \<not> pathTo x y"
  shows "\<not> opposed folly wisdom"
  using assms by blast

lemma the_objection_from_jeremiah_and_isaiah_treats_the_wisdom_that_deceives_as_the_wisdom_opposed_to_folly:
  fixes givesRiseTo contrary :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and wisdom folly :: "'h"
  assumes "givesRiseTo wisdom folly"
    "\<forall> x y. contrary x y \<longrightarrow> \<not> givesRiseTo x y"
  shows "\<not> contrary wisdom folly"
  using assms by blast

lemma the_objection_from_isidore_and_gregory_requires_outward_unresponsiveness_to_have_a_single_inward_explanation:
  fixes response :: "'h \<Rightarrow> 'r"
    and notDisturbed :: "'r"
    and folly wisdom :: "'h"
  assumes "response folly = notDisturbed"
    "response wisdom = notDisturbed"
    "\<forall> x y. response x = response y \<longrightarrow> x = y"
  shows "folly = wisdom"
  using assms by metis

lemma gregory_assigns_the_gift_of_wisdom_as_a_remedy_for_folly:
  fixes givenAgainst opposedTo :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and wisdom folly :: "'h"
  assumes "givenAgainst wisdom folly"
    "\<forall> x y. givenAgainst x y \<longrightarrow> opposedTo x y"
  shows "opposedTo wisdom folly"
  using assms by blast

lemma a_minor_mistake_does_not_entail_the_defect_in_judgment_about_the_highest_cause_relevant_here:
  fixes errsInMinor lacksHighestJudgment follyInQuestion :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "errsInMinor person"
    "\<not> lacksHighestJudgment person"
    "\<forall> p. follyInQuestion p \<longrightarrow> lacksHighestJudgment p"
  shows "errsInMinor person \<and> \<not> follyInQuestion person"
  using assms by blast

lemma what_counts_as_folly_by_a_worldly_end_can_leave_the_person_ordered_toward_the_true_final_good:
  fixes renouncesEarthlyEnd calledWorldlyFool directsToHighestGood :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "renouncesEarthlyEnd learner"
    "\<forall> p. renouncesEarthlyEnd p \<longrightarrow> calledWorldlyFool p"
    "directsToHighestGood learner"
  shows "\<exists> p. calledWorldlyFool p \<and> directsToHighestGood p"
  using assms by blast

lemma the_deceiving_wisdom_of_the_prophetic_texts_can_be_worldly_wisdom_without_being_right_judgment_by_divine_truth:
  fixes worldly misjudgesDivine giftWisdom :: "'h \<Rightarrow> bool"
    and skill :: "'h"
  assumes "worldly skill \<and> misjudgesDivine skill"
    "\<forall> h. giftWisdom h \<longrightarrow> \<not> misjudgesDivine h"
  shows "worldly skill \<and> \<not> giftWisdom skill"
  using assms by blast

lemma failure_to_react_to_an_insult_can_have_different_explanations_in_two_people:
  fixes unmoved recognizesInsult :: "'p \<Rightarrow> bool"
    and discerning impaired :: "'p"
  assumes "unmoved discerning \<and> recognizesInsult discerning"
    "unmoved impaired \<and> \<not> recognizesInsult impaired"
  shows "unmoved discerning \<and> unmoved impaired \<and> discerning \<noteq> impaired"
  using assms by metis

lemma one_unchosen_natural_impairment_is_sufficient_to_refute_the_claim_that_all_such_impairments_are_faults:
  fixes impaired whollyNatural culpable :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "impaired person \<and> whollyNatural person"
    "\<forall> p. whollyNatural p \<longrightarrow> \<not> culpable p"
  shows "\<not> (\<forall> p. impaired p \<longrightarrow> culpable p)"
  using assms by blast

lemma augustines_requirement_of_voluntariness_excludes_fault_when_the_relevant_condition_is_wholly_involuntary:
  fixes voluntary culpable :: "'a \<Rightarrow> bool"
    and impairment :: "'a"
  assumes "\<not> voluntary impairment"
    "\<forall> a. culpable a \<longrightarrow> voluntary a"
  shows "\<not> culpable impairment"
  using assms by blast

lemma denying_any_opposed_precept_would_remove_one_necessary_condition_of_culpability:
  fixes culpable :: "'a \<Rightarrow> bool"
    and opposedTo :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and episode :: "'a"
  assumes "\<forall> c. \<not> opposedTo episode c"
    "\<forall> a. culpable a \<longrightarrow> (\<exists> c. opposedTo a c)"
  shows "\<not> culpable episode"
  using assms by blast

lemma the_opposing_argument_reads_the_loss_described_by_proverbs_as_a_consequence_bearing_on_fault:
  fixes incursLossThroughFolly culpable :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "incursLossThroughFolly person"
    "\<forall> p. incursLossThroughFolly p \<longrightarrow> culpable p"
  shows "culpable person"
  using assms by blast

lemma the_answer_to_the_natural_case_follows_from_the_earlier_distinction_of_impairment_and_voluntary_fault:
  fixes impaired voluntary culpable :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "impaired person"
    "\<not> voluntary person"
    "\<forall> p. culpable p \<longrightarrow> voluntary p"
  shows "impaired person \<and> \<not> culpable person"
  using assms by (rule a_natural_impairment_need_not_be_a_voluntary_fault)

lemma willing_an_activity_that_diverts_attention_can_differ_from_willing_the_resulting_impairment_as_an_end:
  fixes choosesDistraction wantsImpairment indirectlyVoluntary :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "choosesDistraction person"
    "\<not> wantsImpairment person"
    "\<forall> p. choosesDistraction p \<longrightarrow> indirectlyVoluntary p"
  shows "indirectlyVoluntary person \<and> \<not> wantsImpairment person"
  using assms by blast

lemma the_precepts_concerning_attention_to_truth_supply_a_relevant_class_of_commands:
  fixes directsToTruth opposedByVoluntaryNeglect :: "'c \<Rightarrow> bool"
    and precept :: "'c"
  assumes "directsToTruth precept"
    "\<forall> c. directsToTruth c \<longrightarrow> opposedByVoluntaryNeglect c"
  shows "\<exists> c. opposedByVoluntaryNeglect c"
  using assms by blast

lemma absence_of_the_name_folly_from_gregorys_list_excludes_the_relation_only_if_every_effect_is_named_verbatim:
  fixes namedInList flowsFromVice :: "'v \<Rightarrow> bool"
    and folly :: "'v"
  assumes "\<not> namedInList folly"
    "\<forall> v. flowsFromVice v \<longrightarrow> namedInList v"
  shows "\<not> flowsFromVice folly"
  using assms by blast

lemma the_objection_from_the_worlds_wisdom_reads_pauls_predication_as_a_causal_claim:
  fixes featureOfWorldlyWisdom causesFolly :: "'h \<Rightarrow> bool"
    and duplicity :: "'h"
  assumes "featureOfWorldlyWisdom duplicity"
    "\<forall> h. featureOfWorldlyWisdom h \<longrightarrow> causesFolly h"
  shows "causesFolly duplicity"
  using assms by blast

lemma the_objection_from_anger_treats_impairment_due_to_bodily_disturbance_as_evidence_of_the_same_primary_source:
  fixes causesDisturbance principalForMoralFolly :: "'v \<Rightarrow> bool"
    and anger :: "'v"
  assumes "causesDisturbance anger"
    "\<forall> v. causesDisturbance v \<longrightarrow> principalForMoralFolly v"
  shows "principalForMoralFolly anger"
  using assms by blast

lemma the_opposing_argument_reads_proverbs_seven_as_associating_absorption_by_desire_with_failure_of_judgment:
  fixes pursuesPleasure failsToDiscern :: "'p \<Rightarrow> bool"
    and youth :: "'p"
  assumes "pursuesPleasure youth \<and> failsToDiscern youth"
  shows "\<exists> p. pursuesPleasure p \<and> failsToDiscern p"
  using assms by blast

lemma two_effects_named_by_gregory_can_fall_under_folly_without_the_general_name_appearing_as_an_additional_entry:
  fixes listed fallsUnderFolly :: "'v \<Rightarrow> bool"
    and aversion despair :: "'v"
  assumes "listed aversion \<and> listed despair"
    "fallsUnderFolly aversion \<and> fallsUnderFolly despair"
    "aversion \<noteq> despair"
  shows "\<exists> x y. x \<noteq> y \<and> (listed x \<and> fallsUnderFolly x) \<and> (listed y \<and> fallsUnderFolly y)"
  using assms by blast

lemma an_essential_predication_does_not_make_the_subject_a_cause_of_itself:
  fixes priorSource :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and worldlyWisdom follyBeforeGod :: "'h"
  assumes "worldlyWisdom = follyBeforeGod"
    "\<forall> x. \<not> priorSource x x"
  shows "\<not> priorSource worldlyWisdom follyBeforeGod"
  using assms by metis

lemma the_passions_account_of_anger_allows_a_bodily_impediment_to_judgment_to_be_distinguished_from_voluntary_inattention:
  fixes disturbed sensoryImpediment judgesFreely :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "disturbed person"
    "\<forall> p. disturbed p \<longrightarrow> sensoryImpediment p"
    "\<forall> p. judgesFreely p \<longrightarrow> \<not> sensoryImpediment p"
  shows "\<not> judgesFreely person"
  using assms by (rule anger_can_disturb_judgment_indirectly)

end
