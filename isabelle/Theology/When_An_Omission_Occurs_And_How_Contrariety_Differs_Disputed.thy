theory When_An_Omission_Occurs_And_How_Contrariety_Differs_Disputed
  imports Establishing_Equality_And_Crossing_A_Negative_Precept_Disputed
begin

lemma the_objection_that_omission_is_neither_original_nor_actual_needs_an_outward_act_for_every_actual_fault:
  fixes original outwardAct fault :: "'c \<Rightarrow> bool"
    and omission :: "'c"
  assumes "\<not> original omission"
    "\<not> outwardAct omission"
    "\<forall> c. fault c \<longrightarrow> original c \<or> outwardAct c"
  shows "\<not> fault omission"
  using assms by blast

lemma an_unavoidable_nonperformance_challenges_the_equation_of_every_absence_with_voluntary_wrongdoing:
  fixes actAbsent voluntaryWrong :: "'c \<Rightarrow> bool"
    and impediment :: "'c"
  assumes "actAbsent impediment"
    "\<not> voluntaryWrong impediment"
  shows "\<not> (\<forall> c. actAbsent c \<longrightarrow> voluntaryWrong c)"
  using assms by blast

lemma the_absence_of_an_act_before_and_at_its_due_time_can_look_identical_if_the_duty_is_ignored:
  fixes inactive dueNow :: "'t \<Rightarrow> bool"
    and earlier appointed :: "'t"
  assumes "inactive earlier"
    "inactive appointed"
    "\<not> dueNow earlier"
    "dueNow appointed"
  shows "inactive earlier \<and> inactive appointed \<and> earlier \<noteq> appointed"
  using assms by metis

lemma omission_of_goods_associated_with_different_virtues_can_share_one_formal_relation_to_what_is_due:
  fixes virtueOf :: "'a \<Rightarrow> 'v"
    and owing :: "'a \<Rightarrow> bool"
    and one other :: "'a"
  assumes "owing one"
    "owing other"
    "virtueOf one \<noteq> virtueOf other"
  shows "owing one \<and> owing other \<and> one \<noteq> other"
  using assms by metis

lemma james_four_concerns_the_known_good_that_the_person_should_do:
  fixes knowsGood due undone culpablyOmitted :: "'a \<Rightarrow> bool"
    and task :: "'a"
  assumes "knowsGood task"
    "due task"
    "undone task"
    "\<forall> a. knowsGood a \<longrightarrow> due a \<longrightarrow> undone a \<longrightarrow> culpablyOmitted a"
  shows "culpablyOmitted task"
  using assms by blast

lemma an_omission_can_be_imputable_in_the_order_of_human_action_without_a_positive_act_essential_to_it:
  fixes canPrevent duty occursThroughOmission liable :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and positiveAct :: "'p \<Rightarrow> bool"
    and agent :: "'p"
    and event :: "'e"
  assumes "canPrevent agent event"
    "duty agent event"
    "occursThroughOmission agent event"
    "\<not> positiveAct agent"
    "\<forall> p e. canPrevent p e \<longrightarrow> duty p e \<longrightarrow> occursThroughOmission p e \<longrightarrow> liable p e"
  shows "liable agent event \<and> \<not> positiveAct agent"
  using assms by (rule omission_imputable_without_positive_act)

lemma a_present_inability_to_restore_does_not_itself_give_a_fault_of_omission_where_the_person_does_what_they_can:
  fixes possibleNow dueNow culpablyOmitted :: "'c \<Rightarrow> bool"
    and impeded :: "'c"
  assumes "\<not> possibleNow impeded"
    "\<forall> c. dueNow c \<longrightarrow> possibleNow c"
    "\<forall> c. culpablyOmitted c \<longrightarrow> dueNow c"
  shows "\<not> culpablyOmitted impeded"
  using assms by blast

lemma the_same_preceding_impediment_can_be_followed_by_attendance_or_by_omission_at_the_appointed_hour:
  "\<exists>(priorImpediment :: bool \<Rightarrow> bool) (attendsMatins :: bool \<Rightarrow> bool).
    (\<forall>h. priorImpediment h) \<and> (\<exists>h. attendsMatins h) \<and> (\<exists>h. \<not> attendsMatins h)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>awakened. awakened = True"], auto)

lemma a_missing_necessary_condition_can_defeat_full_goodness_without_a_positive_act_of_the_contrary_kind:
  fixes fulfillsDue completeGood positivelyContrary :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "\<not> fulfillsDue omission"
    "\<not> positivelyContrary omission"
    "\<forall> a. completeGood a \<longrightarrow> fulfillsDue a"
  shows "\<not> completeGood omission \<and> \<not> positivelyContrary omission"
  using assms by blast

lemma the_leviticus_argument_requires_equating_the_fault_receiving_greater_expiation_with_omission_without_qualification:
  fixes expiation gravity :: "'c \<Rightarrow> nat"
    and assertedOmission transgression :: "'c"
  assumes "expiation transgression < expiation assertedOmission"
    "\<forall> x y. expiation x < expiation y \<longrightarrow> gravity x < gravity y"
  shows "gravity transgression < gravity assertedOmission"
  using assms by blast

lemma the_argument_from_the_higher_good_needs_the_same_kind_of_opposition_in_both_comparisons:
  fixes opposedGood wrongGravity :: "'c \<Rightarrow> nat"
    and omission breach :: "'c"
  assumes "opposedGood breach < opposedGood omission"
    "\<forall> x y. opposedGood x < opposedGood y \<longrightarrow> wrongGravity x < wrongGravity y"
  shows "wrongGravity breach < wrongGravity omission"
  using assms by blast

lemma a_strict_classification_of_omission_and_a_broad_classification_of_transgression_cannot_be_compared_without_equalizing_scope:
  fixes strictOmission mortal broadCommission :: "'c \<Rightarrow> bool"
    and minorCase :: "'c"
  assumes "\<forall> c. strictOmission c \<longrightarrow> mortal c"
    "broadCommission minorCase"
    "\<not> mortal minorCase"
  shows "(\<forall> c. strictOmission c \<longrightarrow> mortal c) \<and> (\<exists> c. broadCommission c \<and> \<not> mortal c)"
  using assms by blast

lemma the_objectors_penalty_comparison_requires_assigning_a_separate_kind_of_punishment_exclusively_to_each_fault:
  fixes penalty gravity :: "'c \<Rightarrow> nat"
    and omission breach :: "'c"
  assumes "penalty breach < penalty omission"
    "\<forall> x y. penalty x < penalty y \<longrightarrow> gravity x < gravity y"
  shows "gravity breach < gravity omission"
  using assms by blast

lemma the_contrarys_argument_from_difficulty_requires_blame_to_increase_for_failing_an_easier_duty_other_things_equal:
  fixes difficulty blameForFailure :: "'c \<Rightarrow> nat"
    and restraint positiveTask :: "'c"
  assumes "difficulty restraint < difficulty positiveTask"
    "\<forall> a b. difficulty a < difficulty b \<longrightarrow> blameForFailure b < blameForFailure a"
  shows "blameForFailure positiveTask < blameForFailure restraint"
  using assms by blast

lemma a_specific_omission_committed_with_contempt_can_be_graver_than_an_instance_under_the_broader_term:
  fixes omission knowingContempt :: "'c \<Rightarrow> bool"
    and aggravated ordinary :: "'c"
  assumes "omission aggravated"
    "omission ordinary"
    "knowingContempt aggravated"
    "\<not> knowingContempt ordinary"
  shows "omission aggravated \<and> omission ordinary \<and> aggravated \<noteq> ordinary"
  using assms by metis

lemma positively_opposing_the_due_good_implies_its_absence_but_the_absence_alone_does_not_imply_the_positive_contrary:
  fixes contraryToVirtue lacksAct :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "lacksAct omission"
    "\<not> contraryToVirtue omission"
    "\<forall> a. contraryToVirtue a \<longrightarrow> lacksAct a"
  shows "(\<forall> a. contraryToVirtue a \<longrightarrow> lacksAct a) \<and> \<not> (\<forall> a. lacksAct a \<longrightarrow> contraryToVirtue a)"
  using assms by (rule contrariety_entails_absence_without_the_converse)

lemma broad_omission_and_broad_transgression_can_each_include_a_disposition_short_of_their_strict_form:
  fixes broadOmission broadBreach venial :: "'c \<Rightarrow> bool"
    and one other :: "'c"
  assumes "broadOmission one"
    "venial one"
    "broadBreach other"
    "venial other"
  shows "(\<exists> c. broadOmission c \<and> venial c) \<and> (\<exists> c. broadBreach c \<and> venial c)"
  using assms by blast

lemma the_tree_without_good_fruit_in_matthew_challenges_the_assignment_of_only_one_kind_of_loss_to_omission:
  fixes omission sensibleConsequence :: "'c \<Rightarrow> bool"
    and unfruitfulTree :: "'c"
  assumes "omission unfruitfulTree"
    "sensibleConsequence unfruitfulTree"
  shows "\<not> (\<forall> c. omission c \<longrightarrow> \<not> sensibleConsequence c)"
  using assms by blast

end
