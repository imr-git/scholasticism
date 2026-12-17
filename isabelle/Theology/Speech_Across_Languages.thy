theory Speech_Across_Languages
  imports Rapture_And_Knowledge
begin

lemma a_universal_teaching_mission_requires_a_means_of_reaching_each_hearer:
  fixes understands speaks :: "'n \<Rightarrow> 'l \<Rightarrow> bool"
    and accessible :: "'n \<Rightarrow> bool"
  assumes "\<forall> n. \<exists> l. speaks n l \<and> understands n l"
    "\<forall> n l. speaks n l \<longrightarrow> understands n l \<longrightarrow> accessible n"
  shows "\<forall> n. accessible n"
  using assms by blast

lemma an_uninterpreted_utterance_can_fail_to_edify_its_hearer:
  fixes speaksInTongue understands edified :: "'s \<Rightarrow> bool"
    and utterance :: "'s"
  assumes "speaksInTongue utterance"
    "\<not> understands utterance"
    "\<forall> s. edified s \<longrightarrow> understands s"
  shows "\<not> (\<forall> s. speaksInTongue s \<longrightarrow> edified s)"
  using assms by blast

end
