theory Nathan_The_Pardon_And_The_Debt_Of_Satisfaction
  imports The_End_Retained_And_The_Limit_Of_Penal_Debt
begin

lemma cessation_of_the_act_removes_every_debt_only_if_the_debt_requires_the_act_to_be_underway:
  fixes later :: "'t"
    and acting liable :: "'t \<Rightarrow> bool"
  assumes "\<not> acting later"
    "\<forall> t. liable t \<longrightarrow> acting t"
  shows "\<not> liable later"
  using assms by blast

lemma the_debt_remaining_after_cessation_of_the_act_and_the_satisfaction_remaining_after_remission_need_not_have_the_same_description:
  fixes ceased reconciled :: "'s"
    and stain debtFromStain satisfaction :: "'s \<Rightarrow> bool"
  assumes "stain ceased"
    "\<forall> s. stain s \<longrightarrow> debtFromStain s"
    "\<not> stain reconciled"
    "\<forall> s. debtFromStain s \<longrightarrow> stain s"
    "satisfaction reconciled"
  shows "(debtFromStain ceased \<and> satisfaction reconciled \<and> \<not> debtFromStain reconciled) \<and> ceased \<noteq> reconciled"
  using assms by metis

lemma the_return_to_virtue_excludes_any_residual_debt_only_when_all_debt_is_classified_as_punishment_without_qualification:
  fixes penitent :: "'p"
    and virtuous penalStrict debt :: "'p \<Rightarrow> bool"
  assumes "virtuous penitent"
    "\<forall> p. virtuous p \<longrightarrow> \<not> penalStrict p"
    "\<forall> p. debt p \<longrightarrow> penalStrict p"
  shows "\<not> debt penitent"
  using assms by blast

lemma a_virtuous_agent_can_owe_reparation_precisely_because_virtue_disposes_the_agent_to_make_good_an_earlier_wrong:
  fixes reconciled :: "'p"
    and virtuous injuredNeighbor mustRepair penalStrict :: "'p \<Rightarrow> bool"
  assumes "virtuous reconciled"
    "injuredNeighbor reconciled"
    "\<forall> p. virtuous p \<longrightarrow> injuredNeighbor p \<longrightarrow> mustRepair p"
    "\<forall> p. virtuous p \<longrightarrow> \<not> penalStrict p"
  shows "(mustRepair reconciled \<and> \<not> penalStrict reconciled) \<and> \<not> (\<forall> p. mustRepair p \<longrightarrow> penalStrict p)"
  using assms by blast

lemma complete_healing_of_the_only_illness_being_treated_would_end_the_reason_for_the_medicine:
  fixes recovered :: "'p"
    and sound needsRemedy :: "'p \<Rightarrow> bool"
  assumes "sound recovered"
    "\<forall> p. sound p \<longrightarrow> \<not> needsRemedy p"
  shows "\<not> needsRemedy recovered"
  using assms by blast

lemma healing_the_will_can_leave_three_distinct_objects_for_reparation_other_powers_the_order_of_justice_and_the_witnesses_scandal:
  fixes penitent :: "'p"
    and healed otherPower debt scandal train restore edify :: "'p \<Rightarrow> bool"
  assumes "healed penitent"
    "otherPower penitent \<and> debt penitent \<and> scandal penitent"
    "\<forall> p. otherPower p \<longrightarrow> train p"
    "\<forall> p. debt p \<longrightarrow> restore p"
    "\<forall> p. scandal p \<longrightarrow> edify p"
  shows "healed penitent \<and> train penitent \<and> restore penitent \<and> edify penitent"
  using assms by blast

lemma nathans_assurance_to_david_and_the_subsequent_loss_distinguish_the_person_pardoned_from_the_child_who_dies:
  fixes David child :: "'p"
    and pardoned spared dies committed :: "'p \<Rightarrow> bool"
  assumes "pardoned David \<and> spared David"
    "dies child"
    "\<forall> p. spared p \<longrightarrow> \<not> dies p"
    "committed David"
    "\<not> committed child"
  shows "(pardoned David \<and> committed David \<and> dies child \<and> David \<noteq> child) \<and> \<not> (\<forall> p. dies p \<longrightarrow> committed p)"
  using assms by metis

lemma forgiven_guilt_and_accepted_reparation_can_coexist_when_the_burden_is_chosen_for_the_sake_of_restoring_justice:
  fixes penitent :: "'p"
    and reconciled guilty repairDue satisfaction burden voluntary :: "'p \<Rightarrow> bool"
  assumes "reconciled penitent"
    "\<forall> p. reconciled p \<longrightarrow> \<not> guilty p"
    "repairDue penitent"
    "\<forall> p. repairDue p \<longrightarrow> satisfaction p"
    "burden penitent"
    "\<forall> p. reconciled p \<longrightarrow> satisfaction p \<longrightarrow> voluntary p"
  shows "(\<not> guilty penitent \<and> satisfaction penitent) \<and> (burden penitent \<and> voluntary penitent) \<and> \<not> (\<forall> p. satisfaction p \<longrightarrow> guilty p)"
proof -
 note h = forgiveness_can_leave_a_debt_of_satisfaction[where reconciled=reconciled and guilt=guilty and restitutionDue=repairDue and satisfaction=satisfaction and a=penitent, OF assms(1-4)]
 from h assms(1,5,6) show ?thesis by blast
qed

end
