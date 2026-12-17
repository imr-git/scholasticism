theory Why_Choice_Can_Precede_Habit
  imports Knowing_The_Loss_And_Choosing_The_Gain
begin

lemma restricting_unjust_action_in_the_unjust_persons_manner_to_a_habit_transfers_to_malice_only_if_every_deliberate_wrong_has_that_manner:
  fixes malicious characteristic habit :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. malicious a \<longrightarrow> characteristic a"
    "\<forall> a. characteristic a \<longrightarrow> habit a"
  shows "\<forall> a. malicious a \<longrightarrow> habit a"
  using assms by blast

lemma choosing_an_injustice_does_not_suffice_for_the_pleasure_and_absence_of_grave_resistance_characteristic_of_a_formed_habit:
  fixes disputed :: "'a"
    and chooses delights resists characteristic :: "'a \<Rightarrow> bool"
  assumes "chooses disputed"
    "resists disputed"
    "\<forall> a. characteristic a \<longrightarrow> delights a \<and> \<not> resists a"
  shows "(chooses disputed \<and> \<not> characteristic disputed) \<and> \<not> (\<forall> a. chooses a \<longrightarrow> characteristic a)"
  using assms by blast

lemma gradual_defection_would_require_a_habit_before_every_deliberate_wrong_if_all_its_relevant_antecedents_were_habits:
  fixes deliberate :: "'a \<Rightarrow> bool"
    and precedes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and defect habit :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. deliberate a \<longrightarrow> (\<exists> b. precedes b a \<and> defect b)"
    "\<forall> b a. precedes b a \<longrightarrow> defect b \<longrightarrow> habit a"
  shows "\<forall> a. deliberate a \<longrightarrow> habit a"
  using assms by blast

lemma a_defect_preceding_a_deliberate_wrong_can_remove_a_restraint_without_first_qualifying_as_an_acquired_vice:
  fixes onset :: "'a"
    and lostRestraint precedingDisorder deliberate habit :: "'a \<Rightarrow> bool"
  assumes "lostRestraint onset \<and> deliberate onset \<and> \<not> habit onset"
    "\<forall> a. lostRestraint a \<longrightarrow> precedingDisorder a"
  shows "(precedingDisorder onset \<and> deliberate onset \<and> \<not> habit onset) \<and> \<not> (\<forall> a. precedingDisorder a \<longrightarrow> habit a)"
  using assms by blast

lemma the_division_between_passion_and_habit_forces_a_habit_only_when_taken_as_exhaustive_of_acquired_inclinations:
  fixes deliberate further passion habit :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. deliberate a \<longrightarrow> further a"
    "\<forall> a. further a \<longrightarrow> passion a \<or> habit a"
    "\<forall> a. deliberate a \<longrightarrow> \<not> passion a"
  shows "\<forall> a. deliberate a \<longrightarrow> habit a"
  using assms by blast

lemma removing_a_restraint_can_defeat_the_exhaustive_division_of_inclining_conditions_into_passion_and_acquired_habit:
  fixes released :: "'a"
    and restraintGone inclination passion habit :: "'a \<Rightarrow> bool"
  assumes "restraintGone released \<and> \<not> passion released \<and> \<not> habit released"
    "\<forall> a. restraintGone a \<longrightarrow> inclination a"
  shows "\<not> (\<forall> a. inclination a \<longrightarrow> passion a \<or> habit a)"
  using assms by blast

lemma the_analogy_from_a_good_choice_before_a_virtuous_habit_yields_only_a_particular_possible_wrong_choice_before_vice:
  fixes good bad virtue vice :: "'a \<Rightarrow> bool"
  assumes "\<exists> a. good a \<and> \<not> virtue a"
    "(\<exists> a. good a \<and> \<not> virtue a) \<longrightarrow> (\<exists> a. bad a \<and> \<not> vice a)"
  shows "(\<exists> a. bad a \<and> \<not> vice a) \<and> \<not> (\<forall> a. bad a \<longrightarrow> vice a)"
  using assms by blast

lemma a_good_subject_can_exist_without_culpable_evil_although_every_culpable_evil_requires_a_naturally_good_subject:
  fixes sound :: "'p"
    and naturalGood fault :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. fault p \<longrightarrow> naturalGood p"
    "naturalGood sound \<and> \<not> fault sound"
  shows "(\<forall> p. fault p \<longrightarrow> naturalGood p) \<and> (\<exists> p. naturalGood p \<and> \<not> fault p) \<and> \<not> (\<forall> p. naturalGood p \<longrightarrow> fault p)"
  using assms by blast

lemma lost_hope_or_lost_fear_can_release_a_deliberate_choice_before_a_habit_of_the_specific_offense_is_acquired:
  fixes caseAct :: "'a"
    and lostHope lostFear unrestrained chooses habit malicious :: "'a \<Rightarrow> bool"
  assumes "(lostHope caseAct \<or> lostFear caseAct) \<and> chooses caseAct \<and> \<not> habit caseAct"
    "\<forall> a. lostHope a \<or> lostFear a \<longrightarrow> unrestrained a"
    "\<forall> a. unrestrained a \<longrightarrow> chooses a \<longrightarrow> malicious a"
  shows "(malicious caseAct \<and> \<not> habit caseAct) \<and> \<not> (\<forall> a. malicious a \<longrightarrow> habit a)"
proof -
 have u: "unrestrained caseAct" using assms(1,2) by blast
 have f: "unrestrained caseAct \<and> chooses caseAct \<and> \<not> habit caseAct" using u assms(1) by blast
 note n = a_removed_restraint_can_allow_malice_without_a_settled_vice[where restraintRemoved=unrestrained and deliberateWrong=chooses and viciousHabit=habit and malicious=malicious and a=caseAct, OF f assms(3)]
 from f n assms(3) show ?thesis by blast
qed

end
