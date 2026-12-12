theory Prudence_And_Imprudence
  imports Prudence_Gift_Of_Counsel
begin

lemma a_bare_absence_of_prudence_can_lack_the_conditions_of_fault:
  fixes lacksPrudence dueToExercise culpablyImprudent :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "lacksPrudence child"
    "\<not> dueToExercise child"
    "\<forall> p. culpablyImprudent p \<longrightarrow> dueToExercise p"
  shows "lacksPrudence child \<and> \<not> culpablyImprudent child"
  using assms by blast

lemma a_common_disorder_can_have_a_distinct_failure_at_each_practical_stage:
  fixes stage :: "'f \<Rightarrow> 's"
    and rashness inconsideration :: "'f"
    and counsel judgmentStage :: "'s"
  assumes "stage rashness = counsel"
    "stage inconsideration = judgmentStage"
    "counsel \<noteq> judgmentStage"
  shows "rashness \<noteq> inconsideration"
  using assms by metis

lemma rushing_past_a_required_stage_defeats_due_counsel:
  fixes needed examined :: "'a \<Rightarrow> 's \<Rightarrow> bool"
    and dulyCounselled :: "'a \<Rightarrow> bool"
    and act :: "'a"
    and step :: "'s"
  assumes "needed act step"
    "\<not> examined act step"
    "\<forall> a s. dulyCounselled a \<longrightarrow> needed a s \<longrightarrow> examined a s"
  shows "\<not> dulyCounselled act"
  using assms by blast

lemma disregarding_a_required_fact_can_spoil_judgment_even_after_inquiry:
  fixes inquiryOccurred attendsToFact wellGrounded :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "inquiryOccurred act"
    "\<not> attendsToFact act"
    "\<forall> a. wellGrounded a \<longrightarrow> attendsToFact a"
  shows "inquiryOccurred act \<and> \<not> wellGrounded act"
  using assms by blast

lemma inconstancy_can_interrupt_the_process_after_a_settled_judgment:
  assumes "prudential_counselled p \<and> prudential_judged p" "withdrawing"
    "withdrawing \<longrightarrow> \<not> prudential_commanded p"
  shows "prudential_judged p \<and> \<not> practical_application p"
  using assms unfolding practical_application_def by blast

lemma capture_by_sensible_pleasure_can_impede_practical_judgment:
  fixes absorbed availableAttention deliberate :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "absorbed episode"
    "\<forall> a. absorbed a \<longrightarrow> \<not> availableAttention a"
    "\<forall> a. deliberate a \<longrightarrow> availableAttention a"
  shows "\<not> deliberate episode"
  using assms by (rule preoccupation_can_impede_intellectual_abstraction)

end
