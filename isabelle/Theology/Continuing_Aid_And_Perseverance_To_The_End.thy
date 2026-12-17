theory Continuing_Aid_And_Perseverance_To_The_End
  imports Lombard_Perseverance_And_Divine_Love_Arguments A_Deed_That_Has_Ceased_And_The_Range_Of_Avoidability
begin

lemma the_charge_of_a_wasted_gift_presupposes_that_the_gift_was_meant_to_work_independently:
  fixes gift :: "'g"
    and useful perfect independent :: "'g \<Rightarrow> bool"
  assumes "\<not> independent gift"
    "\<forall> g. useful g \<longrightarrow> perfect g \<longrightarrow> independent g"
  shows "\<not> (useful gift \<and> perfect gift)"
  using assms by blast

lemma perfect_grace_in_glory_still_depends_on_conservation_and_so_refutes_the_proposed_criterion_of_perfection:
  fixes glory :: "'s"
    and perfect receivesGood conserved :: "'s \<Rightarrow> bool"
  assumes "perfect glory \<and> receivesGood glory"
    "\<forall> s. receivesGood s \<longrightarrow> conserved s"
  shows "(perfect glory \<and> conserved glory) \<and> \<not> (\<forall> s. conserved s \<longrightarrow> \<not> perfect s)"
  using assms by blast

lemma the_sufficiency_of_the_indwelling_spirit_locates_the_agent_without_limiting_his_operations_to_a_single_effect:
  fixes disciple :: "'p"
    and indwelling sufficient furtherAction :: "'p \<Rightarrow> bool"
  assumes "indwelling disciple"
    "\<forall> p. indwelling p \<longrightarrow> sufficient p"
    "\<forall> p. sufficient p \<longrightarrow> \<not> furtherAction p"
  shows "sufficient disciple \<and> \<not> furtherAction disciple"
  using assms by blast

lemma the_same_spirit_can_give_a_habit_and_also_move_and_protect_the_one_in_whom_he_dwells:
  fixes disciple :: "'p"
    and habit motion :: "'e"
    and worksIn :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and habitual :: "'e \<Rightarrow> bool"
  assumes "worksIn habit disciple \<and> habitual habit"
    "worksIn motion disciple \<and> \<not> habitual motion"
  shows "habit \<noteq> motion \<and> \<not> (\<forall> e. worksIn e disciple \<longrightarrow> habitual e)"
  using assms by metis

lemma repeating_the_same_demand_for_a_further_habit_excludes_any_last_sufficient_habit:
  fixes nextHelp :: "'h \<Rightarrow> 'h"
    and sufficientAsLast :: "'h \<Rightarrow> bool"
    and requiredAfter :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "\<forall> h. requiredAfter (nextHelp h) h"
    "\<forall> h j. sufficientAsLast h \<longrightarrow> \<not> requiredAfter j h"
  shows "\<not> (\<exists> h. sufficientAsLast h)"
  using assms by blast

lemma exclusion_of_a_further_infused_habit_is_compatible_with_a_distinct_help_in_act:
  fixes presentMotion :: "'h"
    and furtherHabit requiredNow :: "'h \<Rightarrow> bool"
  assumes "\<not> furtherHabit presentMotion"
    "requiredNow presentMotion"
    "\<forall> h. furtherHabit h \<longrightarrow> \<not> requiredNow h"
  shows "(\<forall> h. furtherHabit h \<longrightarrow> \<not> requiredNow h) \<and> (\<exists> h. requiredNow h \<and> \<not> furtherHabit h) \<and> \<not> (\<forall> h. \<not> requiredNow h)"
  using assms by blast

lemma a_sound_eye_needs_light_in_order_to_see_just_as_the_justified_person_needs_illumination_to_act_rightly:
  fixes disciple :: "'p"
    and justified seesRightly assisted :: "'p \<Rightarrow> bool"
  assumes "justified disciple"
    "\<forall> p. seesRightly p \<longrightarrow> assisted p"
  shows "justified disciple \<and> \<not> (seesRightly disciple \<and> \<not> assisted disciple)"
  using assms by blast

lemma uncertain_discernment_and_the_motion_of_a_created_agent_give_two_reasons_for_present_help:
  fixes disciple :: "'p"
    and inGrace uncertain needsDirection acts moved :: "'p \<Rightarrow> bool"
  assumes "inGrace disciple"
    "uncertain disciple"
    "\<forall> p. uncertain p \<longrightarrow> needsDirection p"
    "acts disciple"
    "\<forall> p. acts p \<longrightarrow> moved p"
  shows "(inGrace disciple \<and> needsDirection disciple) \<and> moved disciple"
proof (intro conjI)
  from habitual_grace_does_not_remove_the_need_for_present_guidance[where inGrace=inGrace and limitedForesight=uncertain and needsDirection=needsDirection and person=disciple, OF assms(1-3)] show "inGrace disciple" by (rule conjunct1)
  from habitual_grace_does_not_remove_the_need_for_present_guidance[where inGrace=inGrace and limitedForesight=uncertain and needsDirection=needsDirection and person=disciple, OF assms(1-3)] show "needsDirection disciple" by (rule conjunct2)
  from assms(4,5) show "moved disciple" by blast
qed

lemma a_lesser_steady_disposition_can_accompany_virtue_without_proving_lifelong_continuation:
  fixes disciple :: "'p"
    and justified virtues steady :: "'p \<Rightarrow> bool"
  assumes "justified disciple"
    "\<forall> p. justified p \<longrightarrow> virtues p"
    "\<forall> p. virtues p \<longrightarrow> steady p"
  shows "virtues disciple \<and> steady disciple"
  using assms by blast

lemma the_joint_infusion_argument_applies_to_perseverance_under_the_description_of_a_virtue:
  fixes disciple :: "'p"
    and perseverance :: "'v"
    and justified :: "'p \<Rightarrow> bool"
    and virtue :: "'v \<Rightarrow> bool"
    and possesses :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "justified disciple"
    "\<forall> p v. justified p \<longrightarrow> virtue v \<longrightarrow> possesses p v"
    "virtue perseverance"
  shows "possesses disciple perseverance"
  using assms by blast

lemma the_two_objections_reach_steadfastness_under_sadness_and_the_intention_to_persist_while_leaving_actual_final_continuation_open:
  fixes disciple :: "'p"
    and grace steadfast intends finishes :: "'p \<Rightarrow> bool"
  assumes "grace disciple"
    "\<forall> p. grace p \<longrightarrow> steadfast p \<and> intends p"
    "\<not> finishes disciple"
  shows "(steadfast disciple \<and> intends disciple) \<and> \<not> (\<forall> p. steadfast p \<and> intends p \<longrightarrow> finishes p)"
  using assms by blast

lemma a_greater_restorative_gift_can_restore_the_ability_to_persevere_without_making_ability_equivalent_to_its_exercise:
  fixes adam disciple :: "'p"
    and able actuallyPersists :: "'p \<Rightarrow> bool"
  assumes "able adam"
    "able adam \<longrightarrow> able disciple"
    "\<forall> p. able p \<longrightarrow> actuallyPersists p"
  shows "able disciple \<and> actuallyPersists disciple"
  using assms by blast

lemma the_witness_of_adam_separates_help_giving_capacity_from_help_that_brings_perseverance_to_completion:
  fixes adam recipient :: "'p"
    and enabling effective persists :: "'p \<Rightarrow> bool"
  assumes "enabling adam \<and> \<not> persists adam"
    "enabling recipient \<and> effective recipient"
    "\<forall> p. effective p \<longrightarrow> persists p"
  shows "(enabling adam \<and> \<not> effective adam) \<and> (enabling recipient \<and> persists recipient) \<and> \<not> (\<forall> p. enabling p \<longrightarrow> persists p)"
  using assms by blast

lemma the_baptized_can_sincerely_ask_for_preservation_of_the_holiness_they_have_already_received:
  fixes disciple :: "'p"
    and baptized holy asksPreservation canReceivePreservation :: "'p \<Rightarrow> bool"
  assumes "baptized disciple"
    "\<forall> p. baptized p \<longrightarrow> holy p"
    "\<forall> p. baptized p \<longrightarrow> asksPreservation p"
    "\<forall> p. asksPreservation p \<longrightarrow> canReceivePreservation p"
  shows "(holy disciple \<and> asksPreservation disciple) \<and> canReceivePreservation disciple"
  using assms by blast

lemma a_witness_of_present_charity_can_have_both_dispositions_to_persevere_without_having_completed_the_course:
  fixes disciple :: "'p"
    and justNow charity steadfast intends persists finalGood :: "'p \<Rightarrow> bool"
  assumes "justNow disciple"
    "\<forall> p. justNow p \<longrightarrow> charity p"
    "\<not> finalGood disciple"
    "\<forall> p. persists p \<longrightarrow> finalGood p"
    "\<forall> p. justNow p \<longrightarrow> steadfast p \<and> intends p"
  shows "(charity disciple \<and> steadfast disciple \<and> intends disciple) \<and> \<not> (\<forall> p. charity p \<longrightarrow> persists p) \<and> \<not> persists disciple"
proof -
  note witness = being_good_for_a_time_does_not_entail_final_perseverance[where disciple=disciple and presentJust=justNow and charityNow=charity and perseveres=persists and finalGood=finalGood, OF assms(1-4)]
  from witness assms(1,3-5) show ?thesis by blast
qed

end
