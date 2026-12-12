theory Faith_Precepts
  imports Faith_Intellectual_Faults
begin

lemma receiving_divine_law_presupposes_some_recognition_of_its_lawgiver:
  fixes receivesDivineLaw subjectToGod recognizesGod :: "'a \<Rightarrow> bool"
    and hearer :: "'a"
  assumes "receivesDivineLaw hearer"
    "\<forall> x. receivesDivineLaw x \<longrightarrow> subjectToGod x"
    "\<forall> x. subjectToGod x \<longrightarrow> recognizesGod x"
  shows "recognizesGod hearer"
  using assms by blast

lemma precepts_for_learning_meditation_and_memory_have_distinct_offices:
  fixes acquisition exercise preservation :: "'p \<Rightarrow> bool"
    and teaching meditation reminder :: "'p"
  assumes "acquisition teaching"
    "exercise meditation"
    "preservation reminder"
  shows "(\<exists> p. acquisition p) \<and> (\<exists> p. exercise p) \<and> (\<exists> p. preservation p)"
  using assms by blast

end
