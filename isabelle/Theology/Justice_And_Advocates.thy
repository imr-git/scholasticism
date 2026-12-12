theory Justice_And_Advocates
  imports Justice_And_Witnesses
begin

lemma the_affirmative_duty_of_advocacy_depends_on_unmet_need:
  fixes vulnerable noOtherHelp canAssist duty :: "'c \<Rightarrow> bool"
    and litigation :: "'c"
  assumes "vulnerable litigation"
    "noOtherHelp litigation"
    "canAssist litigation"
    "\<forall> c. vulnerable c \<longrightarrow> noOtherHelp c \<longrightarrow> canAssist c \<longrightarrow> duty c"
  shows "duty litigation"
  using assms by blast

lemma an_obstacle_of_propriety_differs_from_inability_to_act:
  fixes inappropriateInOrdinaryCase possible inNecessityAllowed :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "inappropriateInOrdinaryCase caseInPoint"
    "inNecessityAllowed caseInPoint"
    "\<forall> c. inNecessityAllowed c \<longrightarrow> possible c"
  shows "inappropriateInOrdinaryCase caseInPoint \<and> possible caseInPoint"
  using assms by blast

lemma intentional_assistance_in_an_unjust_claim_requires_knowledge_of_its_injustice:
  fixes understandsInjustice knowinglyAssists outwardlyAssists :: "'p \<Rightarrow> bool"
    and advocate :: "'p"
  assumes "outwardlyAssists advocate"
    "\<not> understandsInjustice advocate"
    "\<forall> p. knowinglyAssists p \<longrightarrow> understandsInjustice p"
  shows "outwardlyAssists advocate \<and> \<not> knowinglyAssists advocate"
  using assms by blast

lemma reasonable_compensation_for_labor_differs_from_an_excessive_demand:
  fixes moderate dueForLabor unjustByExcess :: "'f \<Rightarrow> bool"
    and fee :: "'f"
  assumes "moderate fee"
    "dueForLabor fee"
    "\<forall> f. unjustByExcess f \<longrightarrow> \<not> moderate f"
  shows "dueForLabor fee \<and> \<not> unjustByExcess fee"
  using assms by blast

end
