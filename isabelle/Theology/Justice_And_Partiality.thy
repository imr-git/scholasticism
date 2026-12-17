theory Justice_And_Partiality
  imports Justice_And_Restitution
begin

lemma equal_claims_require_equal_shares_under_the_distributive_measure:
  "proportionate_shares 1 1 first second \<longleftrightarrow> first = second"
  by (simp add: proportionate_shares_def)

lemma fitness_for_a_spiritual_office_can_differ_from_a_comparison_of_personal_excellence:
  fixes betterInGeneral fitterForOffice :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "betterInGeneral first second"
    "fitterForOffice second first"
    "\<forall> p q. fitterForOffice p q \<longrightarrow> \<not> fitterForOffice q p"
  shows "\<not> (\<forall> p q. betterInGeneral p q \<longrightarrow> fitterForOffice p q)"
  using assms by blast

lemma honor_due_to_a_public_office_can_differ_from_favor_for_personal_wealth:
  fixes relevantGround :: "'g \<Rightarrow> bool"
    and office wealthAlone :: "'g"
  assumes "relevantGround office"
    "\<not> relevantGround wealthAlone"
  shows "office \<noteq> wealthAlone"
  using assms by metis

lemma a_finding_based_on_irrelevant_identity_fails_equal_judgment:
  fixes irrelevantFavor preservesEquality justFinding :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "irrelevantFavor caseInPoint"
    "\<forall> c. irrelevantFavor c \<longrightarrow> \<not> preservesEquality c"
    "\<forall> c. justFinding c \<longrightarrow> preservesEquality c"
  shows "\<not> justFinding caseInPoint"
  using assms by blast

end
