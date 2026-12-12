theory Readiness_In_The_Absence_Of_Opportunity_And_The_Fixed_Past_Disputed
  imports Aquinas_Power Moral_Virtue_Connection Enduring_Purpose_And_The_Distribution_Of_Duties_Disputed
begin

lemma the_condition_of_a_newborn_does_not_suffice_for_a_chosen_dedication:
  fixes condition purpose :: "'p \<Rightarrow> bool"
    and newborn :: "'p"
  assumes "condition newborn"
    "\<not> purpose newborn"
  shows "\<not> (\<forall> p. condition p \<longrightarrow> purpose p)"
  by (rule physical_condition_alone_does_not_determine_a_moral_purpose[where bodilyCondition=condition and enduringPurpose=purpose and person=newborn, OF assms])

lemma the_connection_of_virtues_would_exclude_married_persons_only_if_formal_connection_required_every_material_state:
  fixes virtuous married hasMaterialState :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "virtuous person"
    "married person"
    "\<not> hasMaterialState person"
  shows "married person \<and> \<not> (\<forall> p. virtuous p \<longrightarrow> hasMaterialState p)"
  using assms by blast

lemma jeromes_saying_about_restoration_poses_an_objection_only_when_recovering_virtue_requires_recovering_every_past_condition:
  fixes renewedPurpose unexperienced :: "'p \<Rightarrow> bool"
    and penitent :: "'p"
  assumes "renewedPurpose penitent"
    "\<not> unexperienced penitent"
  shows "\<not> (\<forall> p. renewedPurpose p \<longrightarrow> unexperienced p)"
  using assms by blast

lemma a_change_of_state_in_a_lawful_marriage_only_conflicts_with_the_inamissibility_claim_if_the_state_and_the_vow_are_equated:
  fixes changesState breachesVow :: "'a \<Rightarrow> bool"
    and marriage :: "'a"
  assumes "changesState marriage"
    "\<not> breachesVow marriage"
  shows "\<not> (\<forall> a. changesState a \<longrightarrow> breachesVow a)"
  using assms by blast

lemma being_listed_alongside_other_states_does_not_decide_whether_each_has_the_same_formal_ground:
  fixes formOfChastity distinctivePurpose :: "'s \<Rightarrow> bool"
    and first second :: "'s"
  assumes "formOfChastity first \<and> formOfChastity second"
    "distinctivePurpose first \<and> \<not> distinctivePurpose second"
  shows "\<not> (\<forall> s t. formOfChastity s \<longrightarrow> formOfChastity t \<longrightarrow> (distinctivePurpose s \<longleftrightarrow> distinctivePurpose t))"
  using assms by blast

lemma ambroses_praise_of_dedicated_virginity_can_be_related_to_the_special_end_assigned_to_it:
  fixes forContemplation orderedToHigherGood praiseworthy :: "'a \<Rightarrow> bool"
    and dedication :: "'a"
  assumes "forContemplation dedication"
    "\<forall> a. forContemplation a \<longrightarrow> orderedToHigherGood a"
    "\<forall> a. orderedToHigherGood a \<longrightarrow> praiseworthy a"
  shows "praiseworthy dedication"
  by (rule setting_aside_a_lesser_good_can_be_ordered_to_the_good_of_contemplation[where forDivineContemplation=forContemplation and orderedToHigherGood=orderedToHigherGood and praiseworthy=praiseworthy and dedication=dedication, OF assms])

lemma augustines_praise_of_a_dedication_to_god_requires_a_formal_condition_absent_in_the_newborn:
  fixes material purposeForGod dedicatedVirtue :: "'p \<Rightarrow> bool"
    and newborn :: "'p"
  assumes "material newborn"
    "\<not> purposeForGod newborn"
    "\<forall> p. dedicatedVirtue p \<longrightarrow> purposeForGod p"
  shows "material newborn \<and> \<not> dedicatedVirtue newborn"
  using assms by blast

lemma formal_connection_through_prudence_can_hold_in_a_person_lacking_the_opportunity_for_a_particular_virtuous_act:
  fixes hasVirtue rightEnd opportunity :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and prudent :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and held other :: "'v"
  assumes "hasVirtue person held"
    "\<forall> p v. hasVirtue p v \<longrightarrow> prudent p"
    "\<forall> p. prudent p \<longrightarrow> (\<forall> v. rightEnd p v)"
    "\<forall> p v. prudent p \<longrightarrow> rightEnd p v \<longrightarrow> hasVirtue p v"
    "\<not> opportunity person other"
  shows "hasVirtue person other \<and> \<not> opportunity person other"
proof
  have all: "\<forall>v. hasVirtue person v" by (rule perfect_moral_virtues_are_connected_through_prudence[where rightEnd=rightEnd and prudent=prudent, OF assms(1,2,3,4)])
  then show "hasVirtue person other" by blast
  show "\<not> opportunity person other" using assms(5) .
qed

lemma a_renewed_purpose_is_compatible_with_the_impossibility_of_undoing_a_fixed_past_event:
  fixes actual :: "'h"
    and experience :: "'e"
    and occurred :: "'h \<Rightarrow> 'e \<Rightarrow> bool"
    and samePast :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and renewed :: "'h \<Rightarrow> bool"
  assumes "renewed actual"
    "occurred actual experience"
    "\<forall> w v e. samePast w v \<longrightarrow> occurred w e \<longrightarrow> occurred v e"
  shows "renewed actual \<and> \<not> (\<exists> h. samePast actual h \<and> \<not> occurred h experience)"
proof
  show "renewed actual" using assms(1) .
  show "\<not> (\<exists>h. samePast actual h \<and> \<not> occurred h experience)"
    by (rule a_fixed_past_event_cannot_be_unhappened[where actualHistory=actual and event=experience and occurred=occurred and samePast=samePast, OF assms(2,3)])
qed

lemma the_vow_in_augustines_description_adds_a_promise_to_a_deliberately_chosen_purpose:
  fixes vow promise purpose deliberated :: "'a \<Rightarrow> bool"
    and dedication :: "'a"
  assumes "vow dedication"
    "\<forall> a. vow a \<longrightarrow> promise a"
    "\<forall> a. promise a \<longrightarrow> purpose a"
    "\<forall> a. purpose a \<longrightarrow> deliberated a"
  shows "promise dedication \<and> purpose dedication \<and> deliberated dedication"
proof -
  have all: "\<forall>a. vow a \<longrightarrow> promise a \<and> purpose a \<and> deliberated a" by (rule a_vow_implies_purpose_and_prior_deliberation[OF assms(2,3,4)])
  show ?thesis using all assms(1) by blast
qed

lemma the_marital_case_distinguishes_general_chastity_from_the_perpetual_dedication_defined_by_aquinas:
  fixes chaste perpetual special :: "'a \<Rightarrow> bool"
    and marriedAct :: "'a"
  assumes "chaste marriedAct"
    "\<not> perpetual marriedAct"
    "\<forall> a. special a \<longrightarrow> perpetual a"
  shows "\<exists> a. chaste a \<and> \<not> special a"
  by (rule a_special_purpose_can_distinguish_a_dedication_within_chastity[where chaste=chaste and hasPerpetualPurpose=perpetual and specialDedication=special and maritalAct=marriedAct, OF assms])

end
