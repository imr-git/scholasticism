theory Cruelty_And_Clemency
  imports Anger_And_Its_Measure
begin

lemma undue_severity_conflicts_with_the_moderation_of_clemency:
  fixes undueSeverity proportionate clement :: "'a \<Rightarrow> bool"
    and sanction :: "'a"
  assumes "undueSeverity sanction"
    "\<forall> a. undueSeverity a \<longrightarrow> \<not> proportionate a"
    "\<forall> a. clement a \<longrightarrow> proportionate a"
  shows "\<not> clement sanction"
  using assms by blast

lemma excessive_response_to_fault_and_delight_in_suffering_differ_in_their_object:
  fixes considersFault excessiveResponse ignoresFault :: "'a \<Rightarrow> bool"
    and cruelty ferocity :: "'a"
  assumes "considersFault cruelty \<and> excessiveResponse cruelty"
    "ignoresFault ferocity"
    "\<forall> a. ignoresFault a \<longrightarrow> \<not> considersFault a"
  shows "cruelty \<noteq> ferocity"
  using assms by metis

end
