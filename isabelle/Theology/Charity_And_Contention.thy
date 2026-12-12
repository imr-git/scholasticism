theory Charity_And_Contention
  imports Charity_And_Discord
begin

lemma defending_truth_and_speaking_with_due_moderation_are_separate_conditions:
  fixes defendsTruth moderate whollyOrdered :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "defendsTruth speech"
    "\<not> moderate speech"
    "\<forall> a. whollyOrdered a \<longrightarrow> moderate a"
  shows "defendsTruth speech \<and> \<not> whollyOrdered speech"
  using assms by blast

lemma an_attachment_to_ones_own_excellence_can_appear_in_speech:
  fixes prefersOwn insistsVerbally verbalContention :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "prefersOwn person"
    "insistsVerbally person"
    "\<forall> p. prefersOwn p \<longrightarrow> insistsVerbally p \<longrightarrow> verbalContention p"
  shows "verbalContention person"
  using assms by blast

end
