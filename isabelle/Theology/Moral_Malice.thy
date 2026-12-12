theory Moral_Malice
  imports Moral_Weakness
begin

lemma a_known_spiritual_loss_can_be_chosen_for_a_temporal_gain:
  fixes acceptsLoss knowsLoss choosesLoss deliberateMalice :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "acceptsLoss a"
    "knowsLoss a"
    "\<forall> x. acceptsLoss x \<longrightarrow> knowsLoss x \<longrightarrow> choosesLoss x"
    "\<forall> x. choosesLoss x \<longrightarrow> deliberateMalice x"
  shows "deliberateMalice a"
  using assms by blast

lemma acting_from_a_vicious_habit_is_a_choice_of_its_congenial_good:
  fixes usesViciousHabit congenialChoice acceptsLoss malicious :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "usesViciousHabit a"
    "\<forall> x. usesViciousHabit x \<longrightarrow> congenialChoice x"
    "\<forall> x. congenialChoice x \<longrightarrow> acceptsLoss x"
    "\<forall> x. acceptsLoss x \<longrightarrow> malicious x"
  shows "malicious a"
  using assms by blast

lemma a_removed_restraint_can_allow_malice_without_a_settled_vice:
  fixes restraintRemoved deliberateWrong viciousHabit malicious :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "restraintRemoved a \<and> deliberateWrong a \<and> \<not> viciousHabit a"
    "\<forall> x. restraintRemoved x \<longrightarrow> deliberateWrong x \<longrightarrow> malicious x"
  shows "\<not> (\<forall> x. malicious x \<longrightarrow> viciousHabit x)"
  using assms by blast

lemma a_defect_at_the_end_is_graver_than_temporary_interruption:
  fixes corruptEnd temporarilyImpeded :: "'a \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and malice passion :: "'a"
  assumes "corruptEnd malice"
    "temporarilyImpeded passion"
    "\<forall> x y. corruptEnd x \<longrightarrow> temporarilyImpeded y \<longrightarrow> graver x y"
  shows "graver malice passion"
  using assms by blast

end
