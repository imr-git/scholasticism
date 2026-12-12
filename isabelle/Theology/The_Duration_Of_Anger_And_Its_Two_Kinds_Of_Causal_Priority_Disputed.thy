theory The_Duration_Of_Anger_And_Its_Two_Kinds_Of_Causal_Priority_Disputed
  imports Consent_To_Injustice_And_The_Relative_Gravity_Of_Anger_Disputed
begin

lemma a_difference_in_time_does_not_by_itself_explain_the_species_of_angry_disposition:
  fixes quick lasting :: "'a \<Rightarrow> bool"
    and flare grudge :: "'a"
  assumes "quick flare \<and> \<not> lasting flare"
    "\<not> quick grudge \<and> lasting grudge"
  shows "(\<exists> a. quick a \<and> \<not> lasting a) \<and> (\<exists> a. \<not> quick a \<and> lasting a)"
  by (rule quick_onset_and_long_retention_can_distinguish_cases_of_anger[where quickToAnger=quick and holdsAngerLong=lasting and shortFlare=flare and slowGrudge=grudge, OF assms])

lemma duration_alone_cannot_distinguish_retained_sorrow_from_unyielding_insistence_on_redress:
  fixes duration :: "'p \<Rightarrow> 't"
    and causeOf :: "'p \<Rightarrow> 'c"
    and bitter obstinate :: "'p"
  assumes "duration bitter = duration obstinate"
    "causeOf bitter \<noteq> causeOf obstinate"
  shows "\<not> (\<forall> a b. duration a = duration b \<longrightarrow> causeOf a = causeOf b)"
  using assms by blast

lemma classifying_two_episodes_by_their_stage_need_not_classify_them_by_the_disposition_that_explains_their_persistence:
  fixes stage :: "'a \<Rightarrow> 's"
    and disposition :: "'a \<Rightarrow> 'd"
    and flare grudge :: "'a"
  assumes "stage flare = stage grudge"
    "disposition flare \<noteq> disposition grudge"
  shows "\<not> (\<forall> a b. stage a = stage b \<longrightarrow> disposition a = disposition b)"
  using assms by blast

datatype aristotelian_disposition = QuickDisposition | BitterDisposition | ObstinateDisposition
datatype transmitted_description = GallDescription | SettledDescription | RancorDescription

fun anger_counterpart where
  "anger_counterpart QuickDisposition = GallDescription"
| "anger_counterpart BitterDisposition = SettledDescription"
| "anger_counterpart ObstinateDisposition = RancorDescription"

fun recover_anger_disposition where
  "recover_anger_disposition GallDescription = QuickDisposition"
| "recover_anger_disposition SettledDescription = BitterDisposition"
| "recover_anger_disposition RancorDescription = ObstinateDisposition"

lemma the_three_labels_attributed_to_gregory_correspond_to_aristotles_three_descriptions_via_their_characteristic_features:
  "(\<forall>a. recover_anger_disposition (anger_counterpart a) = a) \<and>
   (\<forall>d. anger_counterpart (recover_anger_disposition d) = d)"
proof
  show "\<forall>a. recover_anger_disposition (anger_counterpart a) = a" by (metis anger_counterpart.simps recover_anger_disposition.simps aristotelian_disposition.exhaust)
  show "\<forall>d. anger_counterpart (recover_anger_disposition d) = d" by (metis anger_counterpart.simps recover_anger_disposition.simps transmitted_description.exhaust)
qed

lemma a_disposition_to_retain_a_grievance_can_be_present_without_a_quick_onset:
  fixes bitter remembers persists quick :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "bitter agent"
    "\<forall> x. bitter x \<longrightarrow> remembers x"
    "\<forall> x. remembers x \<longrightarrow> persists x"
    "\<not> quick agent"
  shows "persists agent \<and> \<not> quick agent"
  by (rule lasting_anger_can_outlive_initial_arousal[where bitter=bitter and remembers=remembers and persists=persists and quick=quick and p=agent, OF assms])

lemma fading_sorrow_can_explain_the_end_of_one_grudge_even_when_another_depends_on_a_different_condition:
  fixes griefFades angerPersists :: "'a \<Rightarrow> bool"
    and bitter obstinate :: "'a"
  assumes "griefFades bitter \<and> \<not> angerPersists bitter"
    "griefFades obstinate \<and> angerPersists obstinate"
  shows "bitter \<noteq> obstinate \<and> \<not> (\<forall> a. griefFades a \<longrightarrow> \<not> angerPersists a)"
  using assms by metis

lemma the_third_matthean_stage_of_anger_includes_the_inward_and_expressive_stages_in_aquinass_interpretation:
  fixes inward expressive injuriousWord :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. expressive a \<longrightarrow> inward a"
    "\<forall> a. injuriousWord a \<longrightarrow> expressive a"
  shows "\<forall> a. injuriousWord a \<longrightarrow> inward a \<and> expressive a"
  using assms by blast

lemma derivation_from_sorrow_would_preclude_capital_status_only_if_every_sorrow_were_the_vice_of_acedia_and_no_capital_vice_had_a_prior_cause:
  fixes derivesFromAcedia canBeCapital :: "'v \<Rightarrow> bool"
    and anger :: "'v"
  assumes "derivesFromAcedia anger"
    "\<forall> v. derivesFromAcedia v \<longrightarrow> \<not> canBeCapital v"
  shows "\<not> canBeCapital anger"
  using assms by blast

lemma a_graver_fault_may_be_less_attractive_as_an_end_making_gravity_insufficient_for_ranking_capitality:
  fixes graver moreAttractiveEnd :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and hatred anger :: "'v"
  assumes "graver hatred anger"
    "moreAttractiveEnd anger hatred"
    "\<forall> v w. moreAttractiveEnd v w \<longrightarrow> \<not> moreAttractiveEnd w v"
  shows "\<not> (\<forall> v w. graver v w \<longrightarrow> moreAttractiveEnd v w)"
  using assms by blast

lemma a_gate_to_many_faults_need_not_directly_generate_each_of_the_faults_it_leaves_unchecked:
  fixes removesBarrier directOffspring :: "'v \<Rightarrow> bool"
    and fault :: "'v"
  assumes "removesBarrier fault"
    "\<not> directOffspring fault"
  shows "\<not> (\<forall> v. removesBarrier v \<longrightarrow> directOffspring v)"
  using assms by blast

lemma gregorys_capital_classification_has_two_distinct_explanations_in_the_article:
  fixes apparent motivates hasty prompts :: "'a \<Rightarrow> bool"
    and anger :: "'a"
  assumes "apparent anger"
    "hasty anger"
    "\<forall> a. apparent a \<longrightarrow> motivates a"
    "\<forall> a. hasty a \<longrightarrow> prompts a"
  shows "motivates anger \<and> prompts anger"
  by (rule anger_can_origin_additional_faults_through_end_and_impulse[where apparentJustice=apparent and motivatesByEnd=motivates and hastyImpulse=hasty and promptsHastyAct=prompts and response=anger, OF assms])

lemma sorrow_at_a_perceived_injury_does_not_have_to_be_sorrow_at_spiritual_good:
  fixes grievesAtInjury grievesAtSpiritualGood acedia :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "grievesAtInjury person"
    "\<not> grievesAtSpiritualGood person"
    "\<forall> p. acedia p \<longrightarrow> grievesAtSpiritualGood p"
  shows "\<exists> p. grievesAtInjury p \<and> \<not> acedia p"
  using assms by blast

lemma the_appearance_of_justice_can_make_an_end_more_attractive_than_evil_sought_simply:
  fixes moreAttractive moreGenerative graver :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and anger hatred :: "'v"
  assumes "moreAttractive anger hatred"
    "\<forall> x y. moreAttractive x y \<longrightarrow> moreGenerative x y"
    "graver hatred anger"
  shows "moreGenerative anger hatred \<and> graver hatred anger"
  using assms by blast

lemma removing_a_rational_check_may_open_a_way_to_a_fault_that_anger_does_not_directly_originate:
  fixes disturbedCheck unrestrained directChild :: "'f \<Rightarrow> bool"
    and otherFault :: "'f"
  assumes "disturbedCheck otherFault"
    "\<forall> f. disturbedCheck f \<longrightarrow> unrestrained f"
    "\<not> directChild otherFault"
  shows "\<exists> f. unrestrained f \<and> \<not> directChild f"
  using assms by blast

end
