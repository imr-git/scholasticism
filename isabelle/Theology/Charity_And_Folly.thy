theory Charity_And_Folly
  imports Charity_And_Wisdom
begin

lemma an_impaired_judgment_is_distinguishable_from_no_capacity_to_judge:
  fixes hasCapacity dullExercise :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "hasCapacity agent"
    "dullExercise agent"
  shows "\<not> (\<forall> p. dullExercise p \<longrightarrow> \<not> hasCapacity p)"
  using assms by blast

lemma a_natural_impairment_need_not_be_a_voluntary_fault:
  fixes impaired voluntary culpable :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "impaired person"
    "\<not> voluntary person"
    "\<forall> p. culpable p \<longrightarrow> voluntary p"
  shows "impaired person \<and> \<not> culpable person"
  using assms by blast

lemma absorption_in_sensible_pleasure_can_displace_attention_to_divine_causes:
  fixes absorbed attentionAvailable judgesDivine :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "absorbed episode"
    "\<forall> a. absorbed a \<longrightarrow> \<not> attentionAvailable a"
    "\<forall> a. judgesDivine a \<longrightarrow> attentionAvailable a"
  shows "\<not> judgesDivine episode"
  using assms by (rule preoccupation_can_impede_intellectual_abstraction)

end
