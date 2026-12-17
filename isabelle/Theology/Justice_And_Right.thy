theory Justice_And_Right
  imports Prudence_Precepts
begin

definition meets_due :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "meets_due due delivered \<longleftrightarrow> delivered = due"

lemma two_equal_performances_of_one_debt_have_the_same_external_measure:
  assumes "meets_due due first" "meets_due due second"
  shows "first = second"
  using assms unfolding meets_due_def by simp

lemma an_agreement_can_determine_an_equal_performance_where_nature_leaves_options:
  fixes admissible fixedByAgreement dueByAgreement :: "'p \<Rightarrow> bool"
    and performance :: "'p"
  assumes "admissible performance"
    "fixedByAgreement performance"
    "\<forall> p. admissible p \<longrightarrow> fixedByAgreement p \<longrightarrow> dueByAgreement p"
  shows "dueByAgreement performance"
  using assms by blast

lemma reason_can_recognize_a_fitting_arrangement_through_its_consequences:
  fixes fitInItself fitByConsequence recognizedByReason :: "'a \<Rightarrow> bool"
    and arrangement :: "'a"
  assumes "\<not> fitInItself arrangement"
    "fitByConsequence arrangement"
    "\<forall> a. fitByConsequence a \<longrightarrow> recognizedByReason a"
  shows "recognizedByReason arrangement \<and> \<not> fitInItself arrangement"
  using assms by blast

lemma the_relation_in_which_persons_are_considered_qualifies_the_kind_of_right:
  fixes orderOf :: "'r \<Rightarrow> 'k"
    and household civic :: "'r"
    and domesticOrder publicOrder :: "'k"
  assumes "orderOf household = domesticOrder"
    "orderOf civic = publicOrder"
    "domesticOrder \<noteq> publicOrder"
  shows "household \<noteq> civic"
  using assms by metis

end
