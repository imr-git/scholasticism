theory Magnificence_And_Expense
  imports Faintheartedness_And_Capacity
begin

lemma achievement_proportionate_to_the_height_of_a_power_exemplifies_perfection:
  fixes greatFittingWork realizesPowerWell perfective :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "greatFittingWork work"
    "\<forall> a. greatFittingWork a \<longrightarrow> realizesPowerWell a"
    "\<forall> a. realizesPowerWell a \<longrightarrow> perfective a"
  shows "perfective work"
  using assms by blast

lemma making_in_the_technical_sense_has_a_narrower_extension_than_action_in_general:
  fixes greatAction externalProduct technicalMaking :: "'a \<Rightarrow> bool"
    and contemplation :: "'a"
  assumes "greatAction contemplation"
    "\<not> externalProduct contemplation"
    "\<forall> a. technicalMaking a \<longrightarrow> externalProduct a"
  shows "\<exists> a. greatAction a \<and> \<not> technicalMaking a"
  using assms by blast

lemma the_required_expense_is_measured_by_the_work_to_be_done:
  fixes completedSuitably resourcesProportionate plannedGreatWork :: "'a \<Rightarrow> bool"
    and project :: "'a"
  assumes "plannedGreatWork project"
    "\<not> resourcesProportionate project"
    "\<forall> a. completedSuitably a \<longrightarrow> resourcesProportionate a"
  shows "\<exists> a. plannedGreatWork a \<and> \<not> completedSuitably a"
  using assms by blast

lemma the_difficulty_of_great_expenditure_explains_an_alliance_with_fortitude:
  fixes treatsArduous lesserThanMortalDanger alliedToFortitude :: "'v \<Rightarrow> bool"
    and magnificence :: "'v"
  assumes "treatsArduous magnificence"
    "lesserThanMortalDanger magnificence"
    "\<forall> v. treatsArduous v \<longrightarrow> lesserThanMortalDanger v \<longrightarrow> alliedToFortitude v"
  shows "alliedToFortitude magnificence"
  using assms by blast

end
