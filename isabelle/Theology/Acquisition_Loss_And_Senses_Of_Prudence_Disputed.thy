theory Acquisition_Loss_And_Senses_Of_Prudence_Disputed
  imports Prudence_In_The_Household_And_City_Disputed
begin

lemma the_objection_from_luke_takes_a_comparison_within_a_generation_as_an_unrestricted_ascription_of_prudence:
  fixes childOfAge sinner prudent :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "childOfAge person \<and> prudent person"
    "\<forall> p. childOfAge p \<longrightarrow> sinner p"
  shows "\<exists> p. sinner p \<and> prudent p"
  using assms by blast

lemma a_ranking_of_faith_above_prudence_yields_the_objection_only_if_compatibility_with_sin_descends_that_ranking:
  fixes nobler :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and compatibleWithSin :: "'h \<Rightarrow> bool"
    and faith prudence :: "'h"
  assumes "nobler faith prudence"
    "compatibleWithSin faith"
    "\<forall> x y. nobler x y \<longrightarrow> compatibleWithSin x \<longrightarrow> compatibleWithSin y"
  shows "compatibleWithSin prudence"
  using assms by blast

lemma the_objection_from_good_advice_treats_the_ability_to_give_it_as_sufficient_for_complete_prudence:
  fixes sinner givesAdvice prudent :: "'p \<Rightarrow> bool"
    and adviser :: "'p"
  assumes "sinner adviser \<and> givesAdvice adviser"
    "\<forall> p. givesAdvice p \<longrightarrow> prudent p"
  shows "\<exists> p. sinner p \<and> prudent p"
  using assms by blast

lemma the_ethics_excludes_prudence_in_the_unqualified_sense_where_the_required_goodness_is_absent:
  fixes prudent good sinner :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. prudent p \<longrightarrow> good p"
    "\<forall> p. sinner p \<longrightarrow> \<not> good p"
  shows "\<forall> p. sinner p \<longrightarrow> \<not> prudent p"
  using assms by blast

lemma luke_can_describe_effectiveness_within_a_particular_generation_without_ascribing_unqualified_prudence:
  fixes suitedTo :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and goodEnd :: "'g \<Rightarrow> bool"
    and trulyPrudentAt :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and means :: "'a"
    and endInView :: "'g"
  assumes "suitedTo means endInView"
    "\<not> goodEnd endInView"
    "\<forall> a g. trulyPrudentAt a g \<longrightarrow> goodEnd g"
  shows "suitedTo means endInView \<and> \<not> trulyPrudentAt means endInView"
  using assms by (rule skill_in_choosing_means_to_a_bad_end_is_not_complete_prudence)

lemma the_presence_of_assent_and_the_absence_of_right_appetite_allow_distinct_verdicts_about_faith_and_prudence:
  fixes assents charity rightlyWills formed prudent :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "assents person"
    "\<not> charity person"
    "\<forall> x. formed x \<longrightarrow> rightlyWills x"
    "\<forall> x. rightlyWills x \<longrightarrow> charity x"
    "\<forall> x. prudent x \<longrightarrow> rightlyWills x"
  shows "(assents person \<and> \<not> formed person) \<and> \<not> prudent person"
proof
  show "assents person \<and> \<not> formed person"
    by (rule unformed_faith_lacks_the_perfection_of_virtue[where a=person and assents=assents and charity=charity and formed=formed and rightlyWills=rightlyWills, OF assms(1,2,3,4)])
  show "\<not> prudent person" using assms(2,4,5) by blast
qed

datatype prudential_end = DefectiveEnd | ParticularGoodEnd | GoodOfWholeLife
datatype prudential_assessment = FalsePrudence | LimitedByEnd | LimitedByCommand | CompletePrudence
fun assess_good_counsel :: "prudential_end \<Rightarrow> bool \<Rightarrow> prudential_assessment" where
  "assess_good_counsel DefectiveEnd cmd = FalsePrudence"
| "assess_good_counsel ParticularGoodEnd cmd = LimitedByEnd"
| "assess_good_counsel GoodOfWholeLife False = LimitedByCommand"
| "assess_good_counsel GoodOfWholeLife True = CompletePrudence"

lemma adequate_deliberation_has_four_different_prudential_assessments_depending_on_end_scope_and_command:
  "(\<forall>e cmd. assess_good_counsel e cmd = CompletePrudence \<longleftrightarrow> e = GoodOfWholeLife \<and> cmd = True) \<and>
   (\<forall>cmd. assess_good_counsel DefectiveEnd cmd = FalsePrudence \<and>
          assess_good_counsel ParticularGoodEnd cmd = LimitedByEnd) \<and>
   assess_good_counsel GoodOfWholeLife False = LimitedByCommand"
proof
  show "\<forall>e cmd. assess_good_counsel e cmd = CompletePrudence \<longleftrightarrow> e = GoodOfWholeLife \<and> cmd = True"
  proof (intro allI)
    fix e cmd
    show "assess_good_counsel e cmd = CompletePrudence \<longleftrightarrow> e = GoodOfWholeLife \<and> cmd = True"
      by (cases e; cases cmd; simp)
  qed
qed simp

lemma the_objection_from_practical_resourcefulness_treats_a_particular_level_of_skill_as_required_in_every_graced_person:
  fixes graced resourceful prudent :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "graced person \<and> \<not> resourceful person"
    "\<forall> p. prudent p \<longrightarrow> resourceful p"
  shows "\<not> (\<forall> p. graced p \<longrightarrow> prudent p)"
  using assms by blast

lemma the_objection_from_needing_advice_assumes_prudence_excludes_reliance_on_others:
  fixes graced needsAdvice prudent :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "graced person \<and> needsAdvice person"
    "\<forall> p. prudent p \<longrightarrow> \<not> needsAdvice p"
  shows "\<not> (\<forall> p. graced p \<longrightarrow> prudent p)"
  using assms by blast

lemma the_argument_from_the_young_transfers_a_restriction_on_experienced_judgment_to_all_prudence:
  fixes young graced prudent :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "young learner \<and> graced learner"
    "\<forall> p. young p \<longrightarrow> \<not> prudent p"
  shows "\<not> (\<forall> p. graced p \<longrightarrow> prudent p)"
  using assms by blast

lemma gregorys_condition_on_the_virtues_connects_a_person_in_grace_to_prudent_action:
  fixes graced virtuous prudent :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. graced p \<longrightarrow> virtuous p"
    "\<forall> p. virtuous p \<longrightarrow> prudent p"
  shows "\<forall> p. graced p \<longrightarrow> prudent p"
  using assms by blast

lemma the_anointing_text_allows_sufficiency_for_salvation_without_universal_expertise_in_every_affair:
  fixes knows :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and necessary :: "'a \<Rightarrow> bool"
    and person :: "'p"
    and additionalAffair :: "'a"
  assumes "\<forall> a. necessary a \<longrightarrow> knows person a"
    "\<not> knows person additionalAffair"
  shows "\<not> necessary additionalAffair \<and> \<not> (\<forall> a. knows person a)"
  using assms by blast

lemma a_learner_can_exercise_judgment_by_distinguishing_good_advice_from_bad_advice_received:
  fixes asksAdvice :: "'p \<Rightarrow> bool"
    and accepts :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and sound :: "'a \<Rightarrow> bool"
    and person :: "'p"
    and good bad :: "'a"
  assumes "asksAdvice person"
    "\<forall> a. accepts person a \<longleftrightarrow> sound a"
    "sound good \<and> \<not> sound bad"
  shows "asksAdvice person \<and> accepts person good \<and> \<not> accepts person bad"
  using assms by blast

lemma infused_habit_in_a_baptized_child_is_compatible_with_lacking_a_present_exercise_of_reason:
  fixes baptized infusedHabit useOfReason exercisesPrudence :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "baptized child"
    "\<forall> p. baptized p \<longrightarrow> infusedHabit p"
    "\<not> useOfReason child"
    "\<forall> p. exercisesPrudence p \<longrightarrow> useOfReason p"
  shows "infusedHabit child \<and> \<not> exercisesPrudence child"
  using assms by blast

lemma the_objection_from_synesis_and_gnome_requires_a_common_origin_for_all_habits_in_the_proposed_genus:
  fixes genus :: "'h \<Rightarrow> 'g"
    and natural :: "'h \<Rightarrow> bool"
    and synesis prudence :: "'h"
  assumes "natural synesis"
    "genus synesis = genus prudence"
    "\<forall> x y. genus x = genus y \<longrightarrow> natural x \<longrightarrow> natural y"
  shows "natural prudence"
  using assms by blast

lemma the_appeal_to_age_treats_an_association_with_age_as_sufficient_evidence_of_a_natural_origin:
  fixes followsAge natural :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "followsAge prudence"
    "\<forall> h. followsAge h \<longrightarrow> natural h"
  shows "natural prudence"
  using assms by blast

lemma the_animal_analogy_requires_shared_natural_origin_across_different_kinds_of_practical_direction:
  fixes naturalGuidance :: "'k \<Rightarrow> bool"
    and analogous :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and animal human :: "'k"
  assumes "naturalGuidance animal"
    "analogous animal human"
    "\<forall> x y. analogous x y \<longrightarrow> naturalGuidance x \<longrightarrow> naturalGuidance y"
  shows "naturalGuidance human"
  using assms by blast

lemma the_aristotelian_account_of_intellectual_virtue_assigns_a_role_to_teaching_experience_and_time:
  fixes acquiredIntellectual requiresExperience :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "acquiredIntellectual prudence"
    "\<forall> h. acquiredIntellectual h \<longrightarrow> requiresExperience h"
  shows "requiresExperience prudence"
  using assms by blast

lemma a_natural_orientation_toward_ends_does_not_transfer_to_eubulia_about_means_under_the_restricted_aristotelian_claim:
  fixes listed concernsEnds :: "'h \<Rightarrow> bool"
    and eubulia :: "'h"
  assumes "\<forall> h. listed h \<longrightarrow> concernsEnds h"
    "\<not> concernsEnds eubulia"
  shows "\<not> listed eubulia"
  using assms by blast

lemma the_presence_of_long_experience_prevents_an_inference_from_advanced_age_to_an_exclusively_natural_explanation:
  fixes quieterPassions reliesOnExperience solelyNatural :: "'p \<Rightarrow> bool"
    and elder :: "'p"
  assumes "quieterPassions elder \<and> reliesOnExperience elder"
    "\<forall> p. solelyNatural p \<longrightarrow> \<not> reliesOnExperience p"
  shows "quieterPassions elder \<and> \<not> solelyNatural elder"
  using assms by blast

lemma variation_in_the_means_to_a_human_end_thwarts_a_single_invariant_response:
  fixes fittingResponse :: "'c \<Rightarrow> 'a"
    and first second :: "'c"
  assumes "fittingResponse first \<noteq> fittingResponse second"
  shows "\<not> (\<exists> fixedResponse. \<forall> c. fittingResponse c = fixedResponse)"
  using assms by (rule one_invariant_response_cannot_realize_two_different_circumstantial_means)

lemma the_objection_from_science_treats_lesser_certainty_as_entailing_at_least_the_same_vulnerability_to_forgetting:
  fixes moreCertain :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and lostByForgetting :: "'h \<Rightarrow> bool"
    and science prudence :: "'h"
  assumes "moreCertain science prudence"
    "lostByForgetting science"
    "\<forall> x y. moreCertain x y \<longrightarrow> lostByForgetting x \<longrightarrow> lostByForgetting y"
  shows "lostByForgetting prudence"
  using assms by blast

lemma the_objection_from_experience_requires_the_reverse_of_a_condition_for_acquisition_to_be_sufficient_for_destruction:
  fixes dependsOnExperience dependsOnMemories lostByForgetting :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "dependsOnExperience prudence"
    "\<forall> h. dependsOnExperience h \<longrightarrow> dependsOnMemories h"
    "\<forall> h. dependsOnMemories h \<longrightarrow> lostByForgetting h"
  shows "lostByForgetting prudence"
  using assms by blast

lemma the_objection_from_universals_treats_their_loss_as_excluding_the_habit_itself:
  fixes knowsUniversal prudent :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> knowsUniversal person"
    "\<forall> p. prudent p \<longrightarrow> knowsUniversal p"
  shows "\<not> prudent person"
  using assms by blast

lemma aristotles_distinction_about_forgetting_separates_art_and_prudence_with_respect_to_direct_loss:
  fixes directlyLostByForgetting :: "'h \<Rightarrow> bool"
    and craft prudence :: "'h"
  assumes "directlyLostByForgetting craft \<and> \<not> directlyLostByForgetting prudence"
  shows "craft \<noteq> prudence"
  using assms by metis

lemma a_condition_that_destroys_knowledge_as_such_need_not_directly_destroy_a_habit_involving_appetite_as_well:
  fixes includesCognition requiresRightAppetite :: "'h \<Rightarrow> bool"
    and science prudence :: "'h"
  assumes "includesCognition science \<and> \<not> requiresRightAppetite science"
    "includesCognition prudence \<and> requiresRightAppetite prudence"
  shows "includesCognition science \<and> includesCognition prudence \<and> science \<noteq> prudence"
  using assms by metis

lemma remembering_cases_is_insufficient_for_acquired_prudential_experience_in_the_absence_of_practice_in_right_command:
  fixes remembersCases practicesCommand acquiredExperience :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "remembersCases learner"
    "\<not> practicesCommand learner"
    "\<forall> p. acquiredExperience p \<longrightarrow> practicesCommand p"
  shows "\<not> (\<forall> p. remembersCases p \<longrightarrow> acquiredExperience p)"
  using assms by blast

lemma loss_of_a_necessary_item_of_knowledge_can_impede_the_act_of_prudent_command:
  fixes recalls :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and effectivelyCommands :: "'p \<Rightarrow> bool"
    and agent :: "'p"
    and fact :: "'f"
  assumes "\<not> recalls agent fact"
    "\<forall> p. effectivelyCommands p \<longrightarrow> recalls p fact"
  shows "\<not> effectivelyCommands agent"
  using assms by (rule forgetting_a_necessary_fact_can_impede_a_particular_command)

end
