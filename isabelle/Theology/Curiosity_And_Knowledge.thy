theory Curiosity_And_Knowledge
  imports Study_And_Desire_To_Know
begin

lemma knowing_a_truth_and_well_ordered_pursuit_of_it_can_diverge:
  fixes acquiresTruth soughtForPride wellOrderedInquiry :: "'a \<Rightarrow> bool"
    and inquiry :: "'a"
  assumes "acquiresTruth inquiry"
    "soughtForPride inquiry"
    "\<forall> a. soughtForPride a \<longrightarrow> \<not> wellOrderedInquiry a"
  shows "\<exists> a. acquiresTruth a \<and> \<not> wellOrderedInquiry a"
  using assms by blast

lemma sensory_attention_can_serve_either_a_due_end_or_harmful_backbiting:
  fixes seeksUnderstanding seeksToDisparage wellOrdered :: "'a \<Rightarrow> bool"
    and inquiry scrutiny :: "'a"
  assumes "seeksUnderstanding inquiry"
    "seeksToDisparage scrutiny"
    "\<forall> a. seeksUnderstanding a \<longrightarrow> wellOrdered a"
    "\<forall> a. seeksToDisparage a \<longrightarrow> \<not> wellOrdered a"
  shows "wellOrdered inquiry \<and> \<not> wellOrdered scrutiny"
  using assms by blast

end
