theory The_Infants_Disposition_And_The_Loss_Of_Harmony
  imports Moral_Original_Disorder The_Counterfactual_Of_Eve_And_The_Purity_Of_Mary
begin

lemma anselms_account_of_injustice_as_the_absence_of_what_is_due_excludes_having_the_opposed_justice_in_the_same_respect:
  fixes child :: "'p"
    and owes possesses deprived :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. deprived p \<longleftrightarrow> owes p \<and> \<not> possesses p"
    "deprived child"
  shows "(owes child \<and> \<not> possesses child) \<and> \<not> (\<forall> p. owes p \<longrightarrow> possesses p)"
  using assms by blast

lemma a_disease_can_be_privative_with_respect_to_health_and_positive_with_respect_to_the_arrangement_of_its_parts:
  fixes body soul :: "'d"
    and lacksHarmony hasDisorderedParts pureAbsence :: "'d \<Rightarrow> bool"
  assumes "lacksHarmony body \<and> hasDisorderedParts body"
    "lacksHarmony soul \<and> hasDisorderedParts soul"
    "\<forall> d. pureAbsence d \<longrightarrow> \<not> hasDisorderedParts d"
  shows "(\<not> pureAbsence body \<and> \<not> pureAbsence soul) \<and> \<not> (\<forall> d. lacksHarmony d \<longrightarrow> pureAbsence d)"
  using assms by blast

lemma the_sleeper_with_an_acquired_vice_supplies_a_counterexample_to_identifying_its_settled_possession_with_a_present_culpable_deed:
  fixes sleeper :: "'p"
    and hasVice elicits chargedWithAct :: "'p \<Rightarrow> bool"
  assumes "hasVice sleeper"
    "\<not> elicits sleeper"
    "\<forall> p. chargedWithAct p \<longrightarrow> elicits p"
  shows "(hasVice sleeper \<and> \<not> chargedWithAct sleeper) \<and> \<not> (\<forall> p. hasVice p \<longrightarrow> chargedWithAct p)"
  using assms by blast

lemma liability_attributed_to_a_received_nature_has_a_different_condition_from_the_charge_for_a_new_act_by_its_recipient:
  fixes child :: "'p"
    and nature :: "'n"
    and receives :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and deprived :: "'n \<Rightarrow> bool"
    and inherits elicits personallyActs :: "'p \<Rightarrow> bool"
  assumes "receives child nature"
    "deprived nature"
    "\<forall> p n. receives p n \<longrightarrow> deprived n \<longrightarrow> inherits p"
    "\<not> elicits child"
    "\<forall> p. personallyActs p \<longrightarrow> elicits p"
  shows "(inherits child \<and> \<not> personallyActs child) \<and> \<not> (\<forall> p. inherits p \<longrightarrow> personallyActs p)"
proof -
 note r = the_disorder_of_shared_nature_reaches_its_recipients[where receives=receives and deprived=deprived and inheritsDefect=inherits and p=child and humanNature=nature, OF assms(1-3)]
 from r assms(4,5) show ?thesis by blast
qed

lemma the_absence_of_a_preceding_evil_act_by_the_child_excludes_an_acquired_bad_habit_on_the_objectors_rule:
  fixes child :: "'p"
    and precedingAct acquiredEvil confusedWithOrigin :: "'p \<Rightarrow> bool"
  assumes "\<not> precedingAct child"
    "\<forall> p. acquiredEvil p \<longrightarrow> precedingAct p"
    "\<forall> p. confusedWithOrigin p \<longrightarrow> acquiredEvil p"
  shows "\<not> acquiredEvil child \<and> \<not> confusedWithOrigin child"
  using assms by blast

lemma a_weakened_restraint_can_explain_indirect_inclination_even_when_the_recipient_has_not_formed_a_habit_by_any_personal_act:
  fixes child :: "'s"
    and received lacksRestraint openToDisorder personalAct acquired :: "'s \<Rightarrow> bool"
  assumes "received child"
    "\<forall> p. received p \<longrightarrow> lacksRestraint p"
    "\<forall> p. lacksRestraint p \<longrightarrow> openToDisorder p"
    "\<not> personalAct child"
    "\<forall> p. acquired p \<longrightarrow> personalAct p"
  shows "(openToDisorder child \<and> \<not> acquired child) \<and> \<not> (\<forall> p. openToDisorder p \<longrightarrow> acquired p)"
  using assms by blast

lemma the_infants_innate_inclination_and_possible_later_struggle_distinguish_a_disposition_from_a_present_act_in_augustines_account:
  fixes infant later :: "'s"
    and inclined acts canStruggle liable :: "'s \<Rightarrow> bool"
  assumes "inclined infant \<and> \<not> acts infant"
    "inclined later"
    "\<not> liable later"
    "canStruggle later"
  shows "(inclined infant \<and> \<not> acts infant) \<and> (inclined later \<and> canStruggle later \<and> \<not> liable later) \<and> \<not> (\<forall> s. inclined s \<longrightarrow> acts s)"
  using assms by blast

lemma the_disposition_of_a_composite_nature_can_be_a_habit_in_the_sense_of_health_or_illness_without_being_a_science_or_an_acquired_virtue:
  fixes disorder :: "'d"
    and lost settled broad directlyOrders operative :: "'d \<Rightarrow> bool"
  assumes "lost disorder"
    "\<forall> d. lost d \<longrightarrow> settled d"
    "\<forall> d. settled d \<longrightarrow> broad d"
    "\<not> directlyOrders disorder"
    "\<forall> d. operative d \<longrightarrow> directlyOrders d"
  shows "(broad disorder \<and> \<not> operative disorder) \<and> \<not> (\<forall> d. broad d \<longrightarrow> operative d)"
proof -
 note r = lost_harmony_constitutes_a_disposition_in_the_broad_sense[where settledDisorder=lost and stableDisposition=settled and broadHabit=broad and d=disorder, OF assms(1-3)]
 from r assms(4,5) show ?thesis by blast
qed

end
