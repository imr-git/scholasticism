theory Prudence_And_Negligence
  imports Prudence_And_Imprudence
begin

lemma negligence_requires_attention_that_was_due:
  fixes unattended dueAttention negligent :: "'a \<Rightarrow> bool"
    and matter :: "'a"
  assumes "unattended matter"
    "\<not> dueAttention matter"
    "\<forall> a. negligent a \<longrightarrow> dueAttention a"
  shows "unattended matter \<and> \<not> negligent matter"
  using assms by blast

lemma negligence_opposes_prudence_through_its_principal_act:
  fixes negligent lacksDueSolicitude commandsRightly :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "negligent act"
    "\<forall> a. negligent a \<longrightarrow> lacksDueSolicitude a"
    "\<forall> a. commandsRightly a \<longrightarrow> \<not> lacksDueSolicitude a"
  shows "\<not> commandsRightly act"
  using assms by blast

lemma the_weight_of_what_is_left_undone_bears_on_the_gravity_of_negligence:
  fixes culpablyOmitted necessaryForSalvation grave :: "'a \<Rightarrow> bool"
    and duty :: "'a"
  assumes "culpablyOmitted duty"
    "necessaryForSalvation duty"
    "\<forall> a. culpablyOmitted a \<longrightarrow> necessaryForSalvation a \<longrightarrow> grave a"
  shows "\<exists> a. necessaryForSalvation a \<and> grave a"
  using assms by blast

end
