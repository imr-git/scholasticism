theory Moral_Temptation
  imports Moral_Divine_Causality
begin

lemma temptation_by_persuasion_does_not_necessitate_consent:
  fixes suggested consent sin :: "'a \<Rightarrow> bool"
    and refusedProposal :: "'a"
  assumes "suggested refusedProposal"
    "\<not> consent refusedProposal"
    "\<forall> x. sin x \<longrightarrow> consent x"
  shows "\<not> (\<forall> x. suggested x \<longrightarrow> sin x)"
  using assms by (rule external_suggestion_is_insufficient_without_consent)

lemma imaginative_suggestion_can_influence_practical_judgment:
  fixes salientImage seemsDesirable invitedToChoose :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "salientImage a"
    "\<forall> x. salientImage x \<longrightarrow> seemsDesirable x"
    "\<forall> x. seemsDesirable x \<longrightarrow> invitedToChoose x"
  shows "invitedToChoose a"
  using assms by blast

lemma coercion_cannot_make_an_imputable_fault_necessary:
  fixes disabled resistsPossible imputable necessitated :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "disabled a \<or> resistsPossible a"
    "\<forall> x. disabled x \<longrightarrow> \<not> imputable x"
    "\<forall> x. resistsPossible x \<longrightarrow> \<not> necessitated x"
  shows "\<not> (imputable a \<and> necessitated a)"
  using assms by blast

lemma a_remote_general_cause_need_not_directly_suggest_every_fault:
  fixes directSuggestion disorderedChoice fault :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "disorderedChoice a"
    "\<not> directSuggestion a"
    "\<forall> x. disorderedChoice x \<longrightarrow> fault x"
  shows "\<not> (\<forall> x. fault x \<longrightarrow> directSuggestion x)"
  using assms by blast

end
