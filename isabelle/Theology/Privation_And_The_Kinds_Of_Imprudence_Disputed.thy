theory Privation_And_The_Kinds_Of_Imprudence_Disputed
  imports Divine_Counsel_And_The_Beatitude_Of_Mercy_Disputed Prudence_And_Imprudence Aquinas_TertiaRestorationAndParts
begin

lemma the_objection_from_unwanted_imprudence_moves_from_the_unwanted_defect_to_involuntariness_of_the_deed:
  fixes voluntary fault :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "\<not> voluntary deed"
    "\<forall> a. fault a \<longrightarrow> voluntary a"
  shows "\<not> fault deed"
  using assms by blast

lemma the_objection_from_immaturity_classifies_the_childs_initial_lack_as_a_congenital_defect_distinct_from_original_sin:
  fixes congenital moralFault originalSin :: "'d \<Rightarrow> bool"
    and immaturity :: "'d"
  assumes "congenital immaturity"
    "\<not> originalSin immaturity"
    "\<forall> d. congenital d \<longrightarrow> moralFault d \<longrightarrow> originalSin d"
  shows "\<not> moralFault immaturity"
  using assms by blast

lemma the_objection_from_penance_requires_the_same_imprudence_to_persist_as_that_to_which_pardon_applies:
  fixes remainsAfterPenance fault :: "'d \<Rightarrow> bool"
    and defect :: "'d"
  assumes "remainsAfterPenance defect"
    "\<forall> d. fault d \<longrightarrow> \<not> remainsAfterPenance d"
  shows "\<not> fault defect"
  using assms by blast

lemma the_reading_of_proverbs_as_loss_of_grace_connects_imprudent_dissipation_to_fault:
  fixes squandersTreasure losesGrace fault :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "squandersTreasure act"
    "\<forall> a. squandersTreasure a \<longrightarrow> losesGrace a"
    "\<forall> a. losesGrace a \<longrightarrow> fault a"
  shows "fault act"
  using assms by blast

lemma choosing_a_rash_deed_and_not_choosing_its_deformity_can_be_true_together:
  fixes chooses :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and agent :: "'p"
    and rashAct deformity :: "'o"
  assumes "chooses agent rashAct"
    "\<not> chooses agent deformity"
  shows "chooses agent rashAct \<and> rashAct \<noteq> deformity"
  using assms by metis

lemma the_childs_bare_absence_of_prudence_does_not_establish_the_culpable_privation_due_to_negligence:
  fixes lacksPrudence dueToExercise culpablyImprudent :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "lacksPrudence child"
    "\<not> dueToExercise child"
    "\<forall> p. culpablyImprudent p \<longrightarrow> dueToExercise p"
  shows "lacksPrudence child \<and> \<not> culpablyImprudent child"
  using assms by (rule a_bare_absence_of_prudence_can_lack_the_conditions_of_fault)

lemma restoration_of_infused_prudence_by_penance_does_not_require_restoration_of_the_acquired_habit:
  fixes person :: "'p"
    and restoredByPenance grace :: "'p \<Rightarrow> bool"
    and infusedVirtue :: "'h \<Rightarrow> bool"
    and possesses :: "'p \<Rightarrow> 'h \<Rightarrow> bool"
    and infusedPrudence acquiredPrudence :: "'h"
  assumes "restoredByPenance person"
    "\<forall> x. restoredByPenance x \<longrightarrow> grace x"
    "\<forall> x v. grace x \<longrightarrow> infusedVirtue v \<longrightarrow> possesses x v"
    "infusedVirtue infusedPrudence"
    "\<not> possesses person acquiredPrudence"
  shows "possesses person infusedPrudence \<and> \<not> possesses person acquiredPrudence"
proof
  have allInfused: "\<forall>v. infusedVirtue v \<longrightarrow> possesses person v"
    using assms(1,2,3) by (rule the_common_root_of_infused_virtues_explains_why_they_are_restored_together)
  show "possesses person infusedPrudence" using allInfused assms(4) by blast
  show "\<not> possesses person acquiredPrudence" by (rule assms(5))
qed

lemma universal_participation_in_a_defect_of_reason_entails_a_universal_species_only_under_an_extra_essential_predication:
  fixes fault sharesDisorder essentiallyImprudent :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fault a \<longrightarrow> sharesDisorder a"
    "\<forall> a. sharesDisorder a \<longrightarrow> essentiallyImprudent a"
  shows "\<forall> a. fault a \<longrightarrow> essentiallyImprudent a"
  using assms by blast

lemma the_argument_from_ignorance_treats_proximity_to_moral_action_as_transferring_the_same_causal_classification:
  fixes closerToAction :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and generalCause :: "'v \<Rightarrow> bool"
    and imprudence ignorance :: "'v"
  assumes "closerToAction imprudence ignorance"
    "generalCause ignorance"
    "\<forall> x y. closerToAction x y \<longrightarrow> generalCause y \<longrightarrow> generalCause x"
  shows "generalCause imprudence"
  using assms by blast

lemma different_missing_conditions_yield_different_kinds_of_fault_only_if_the_condition_suffices_to_determine_the_kind:
  fixes resultingKind :: "'c \<Rightarrow> 'v"
    and first second :: "'c"
  assumes "first \<noteq> second"
    "\<forall> x y. resultingKind x = resultingKind y \<longrightarrow> x = y"
  shows "resultingKind first \<noteq> resultingKind second"
  using assms by blast

lemma the_contrary_matches_a_specific_disorder_to_the_specific_virtue_whose_work_it_opposes:
  fixes special :: "'h \<Rightarrow> bool"
    and opposed :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and prudence imprudence :: "'h"
  assumes "special prudence"
    "opposed imprudence prudence"
    "\<forall> x y. opposed x y \<longrightarrow> special y \<longrightarrow> special x"
  shows "special imprudence"
  using assms by blast

lemma a_feature_present_in_every_fault_by_participation_can_still_fail_to_define_the_species_of_every_fault:
  fixes fault sharesDisorder essentiallyImprudent :: "'a \<Rightarrow> bool"
    and otherFault :: "'a"
  assumes "\<forall> a. fault a \<longrightarrow> sharesDisorder a"
    "fault otherFault \<and> \<not> essentiallyImprudent otherFault"
  shows "sharesDisorder otherFault \<and> \<not> (\<forall> a. fault a \<longrightarrow> essentiallyImprudent a)"
  using assms by blast

lemma ignorance_outside_a_persons_power_is_distinguishable_from_the_negligence_that_can_make_ignorance_culpable:
  fixes invincible canLearn duty negligent :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "invincible act"
    "\<forall> x. invincible x \<longrightarrow> \<not> canLearn x"
    "\<forall> x. negligent x \<longrightarrow> duty x \<and> canLearn x"
  shows "\<not> negligent act"
  using assms by (rule invincible_ignorance_is_not_negligence)

datatype prudential_stage = CounselStage | JudgmentStage | CommandStage
fun impaired_prudential_stage :: "prudential_part \<Rightarrow> prudential_stage option" where
  "impaired_prudential_stage Memory = Some CounselStage"
| "impaired_prudential_stage Teachableness = Some CounselStage"
| "impaired_prudential_stage Reasoning = Some CounselStage"
| "impaired_prudential_stage Circumspection = Some JudgmentStage"
| "impaired_prudential_stage Caution = Some JudgmentStage"
| "impaired_prudential_stage Foresight = Some CommandStage"
| "impaired_prudential_stage Understanding = Some CommandStage"
| "impaired_prudential_stage Quick_Discovery = Some CommandStage"
| "impaired_prudential_stage _ = None"

lemma every_integral_condition_of_prudence_is_assigned_to_one_of_the_three_acts_whose_disorder_explains_imprudence:
  "(\<forall>p. impaired_prudential_stage p \<noteq> None \<longleftrightarrow> prudential_kind p = Integral_Part) \<and>
   (\<forall>k. \<exists>p. impaired_prudential_stage p = Some k)"
proof
  show "\<forall>p. impaired_prudential_stage p \<noteq> None \<longleftrightarrow> prudential_kind p = Integral_Part"
    by (rule allI, rename_tac p, case_tac p, simp_all)
  show "\<forall>k. \<exists>p. impaired_prudential_stage p = Some k"
  proof
    fix k
    show "\<exists>p. impaired_prudential_stage p = Some k"
    proof (cases k)
      case CounselStage then show ?thesis by (intro exI[where x=Memory]) simp
    next
      case JudgmentStage then show ?thesis by (intro exI[where x=Circumspection]) simp
    next
      case CommandStage then show ?thesis by (intro exI[where x=Foresight]) simp
    qed
  qed
qed

lemma opposition_to_the_gift_of_counsel_excludes_opposition_to_prudence_only_if_every_disorder_has_one_opposed_habit:
  fixes opposedToRashness :: "'v \<Rightarrow> bool"
    and counsel prudence :: "'v"
  assumes "opposedToRashness counsel"
    "\<forall> x y. opposedToRashness x \<longrightarrow> opposedToRashness y \<longrightarrow> x = y"
    "counsel \<noteq> prudence"
  shows "\<not> opposedToRashness prudence"
  using assms by blast

lemma deriving_temerity_from_pride_excludes_it_from_imprudence_only_if_causal_origin_settles_classification:
  fixes fromPride underImprudence :: "'v \<Rightarrow> bool"
    and rashness :: "'v"
  assumes "fromPride rashness"
    "\<forall> v. fromPride v \<longrightarrow> \<not> underImprudence v"
  shows "\<not> underImprudence rashness"
  using assms by blast

lemma excessive_slowness_also_supplies_a_counterexample_to_counsel_that_fits_its_time:
  fixes missedOpportunity timely dulyCounselled :: "'a \<Rightarrow> bool"
    and delayed :: "'a"
  assumes "missedOpportunity delayed"
    "\<forall> a. missedOpportunity a \<longrightarrow> \<not> timely a"
    "\<forall> a. dulyCounselled a \<longrightarrow> timely a"
  shows "\<not> dulyCounselled delayed"
  using assms by blast

lemma the_proverbial_image_of_stumbling_in_darkness_links_failure_to_see_the_way_with_a_defect_in_guidance:
  fixes stumblesInDarkness lacksGuidance underImprudence :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "stumblesInDarkness act"
    "\<forall> a. stumblesInDarkness a \<longrightarrow> lacksGuidance a"
    "\<forall> a. lacksGuidance a \<longrightarrow> underImprudence a"
  shows "underImprudence act"
  using assms by blast

lemma a_failure_of_right_counsel_can_oppose_the_virtue_and_the_gift_under_different_roles:
  fixes fostersRightCounsel opposedByRashness :: "'h \<Rightarrow> bool"
    and prudence gift :: "'h"
  assumes "fostersRightCounsel prudence \<and> fostersRightCounsel gift"
    "\<forall> h. fostersRightCounsel h \<longrightarrow> opposedByRashness h"
  shows "opposedByRashness prudence \<and> opposedByRashness gift"
  using assms by blast

lemma despising_a_rule_and_being_swept_along_by_passion_can_be_distinct_routes_to_precipitate_action:
  fixes despisesRule drivenByImpulse bypassesCounsel :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "despisesRule first \<and> drivenByImpulse second \<and> \<not> despisesRule second"
    "\<forall> a. despisesRule a \<longrightarrow> bypassesCounsel a"
    "\<forall> a. drivenByImpulse a \<longrightarrow> bypassesCounsel a"
  shows "bypassesCounsel first \<and> bypassesCounsel second \<and> first \<noteq> second"
  using assms by metis

lemma skipping_a_required_consideration_is_a_direct_failure_of_due_counsel:
  fixes needed examined :: "'a \<Rightarrow> 's \<Rightarrow> bool"
    and dulyCounselled :: "'a \<Rightarrow> bool"
    and act :: "'a"
    and step :: "'s"
  assumes "needed act step"
    "\<not> examined act step"
    "\<forall> a s. dulyCounselled a \<longrightarrow> needed a s \<longrightarrow> examined a s"
  shows "\<not> dulyCounselled act"
  using assms by (rule rushing_past_a_required_stage_defeats_due_counsel)

end
