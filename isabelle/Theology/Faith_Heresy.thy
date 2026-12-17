theory Faith_Heresy
  imports Faith_Unbelief
begin

lemma selection_by_private_judgment_can_break_professed_fidelity:
  fixes professes :: "'a \<Rightarrow> bool"
    and handedDown :: "'t \<Rightarrow> bool"
    and accepts :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and disciple :: "'a"
    and teaching :: "'t"
  assumes "professes disciple"
    "handedDown teaching"
    "\<not> accepts disciple teaching"
  shows "\<not> (\<forall> x. professes x \<longrightarrow> (\<forall> t. handedDown t \<longrightarrow> accepts x t))"
  using assms by blast

lemma a_consequence_can_bear_indirectly_on_an_article:
  fixes article consequence :: "bool"
  assumes "article \<longrightarrow> consequence"
    "\<not> consequence"
  shows "\<not> article"
  using assms by blast

lemma seeking_correction_presupposes_time_for_an_answer:
  fixes underAdmonition opportunityToRespond completedWithoutInterval :: "'s \<Rightarrow> bool"
    and firstNotice :: "'s"
  assumes "underAdmonition firstNotice"
    "\<forall> s. underAdmonition s \<longrightarrow> opportunityToRespond s"
    "\<forall> s. opportunityToRespond s \<longrightarrow> \<not> completedWithoutInterval s"
  shows "\<not> completedWithoutInterval firstNotice"
  using assms by blast

lemma charity_extends_penance_to_the_returning_person:
  fixes returned seeksSpiritualGood admitsToPenance relapsed :: "'a \<Rightarrow> bool"
    and penitent :: "'a"
  assumes "returned penitent"
    "relapsed penitent"
    "\<forall> x. returned x \<longrightarrow> seeksSpiritualGood x"
    "\<forall> x. seeksSpiritualGood x \<longrightarrow> admitsToPenance x"
  shows "relapsed penitent \<and> admitsToPenance penitent"
  using assms by blast

end
