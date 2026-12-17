theory Moral_Wounds
  imports Moral_Capital_Vices
begin

lemma contrary_practice_weakens_inclination_to_virtue:
  fixes sins inclinesContrary lessReadyForVirtue :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "sins a"
    "\<forall> x. sins x \<longrightarrow> inclinesContrary x"
    "\<forall> x. inclinesContrary x \<longrightarrow> lessReadyForVirtue x"
  shows "lessReadyForVirtue a"
  using assms by blast

lemma impediments_leave_the_natural_root_of_virtue:
  fixes rational retainsRoot impeded :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "rational a"
    "impeded a"
    "\<forall> x. rational x \<longrightarrow> retainsRoot x"
  shows "impeded a \<and> retainsRoot a"
  using assms by blast

lemma four_wounds_answer_to_four_powers:
  fixes losesOrder :: "'a \<Rightarrow> bool"
    and dulledReason perverseWill weakIrascible unruledDesire :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "losesOrder a"
    "\<forall> x. losesOrder x \<longrightarrow> dulledReason x"
    "\<forall> x. losesOrder x \<longrightarrow> perverseWill x"
    "\<forall> x. losesOrder x \<longrightarrow> weakIrascible x"
    "\<forall> x. losesOrder x \<longrightarrow> unruledDesire x"
  shows "dulledReason a \<and> perverseWill a \<and> weakIrascible a \<and> unruledDesire a"
  using assms by blast

lemma disorder_in_action_presupposes_the_natural_subject:
  fixes created naturalOrder dueActOrder sinful :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "created a"
    "sinful a"
    "\<forall> x. created x \<longrightarrow> naturalOrder x"
    "\<forall> x. sinful x \<longrightarrow> \<not> dueActOrder x"
  shows "naturalOrder a \<and> \<not> dueActOrder a"
  using assms by blast

lemma loss_of_a_preserving_gift_can_account_for_mortality:
  fixes losesJustice losesProtection corruptible exposed :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "losesJustice a"
    "corruptible a"
    "\<forall> x. losesJustice x \<longrightarrow> losesProtection x"
    "\<forall> x. corruptible x \<longrightarrow> losesProtection x \<longrightarrow> exposed x"
  shows "exposed a"
  using assms by blast

lemma material_corruptibility_and_original_preservation_can_coexist:
  fixes corruptibleByMatter givenPreservation preserved :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "corruptibleByMatter a"
    "givenPreservation a"
    "\<forall> x. givenPreservation x \<longrightarrow> preserved x"
  shows "\<exists> x. corruptibleByMatter x \<and> preserved x"
  using assms by blast

end
