theory Failures_Of_Persistence
  imports Perseverance_And_Duration
begin

lemma yielding_under_overwhelming_pressure_does_not_establish_excessive_softness:
  fixes yields weakPressure defectOfSoftness :: "'a \<Rightarrow> bool"
    and caseOfDuress :: "'a"
  assumes "yields caseOfDuress"
    "\<not> weakPressure caseOfDuress"
    "\<forall> a. defectOfSoftness a \<longrightarrow> weakPressure a"
  shows "\<not> (\<forall> a. yields a \<longrightarrow> defectOfSoftness a)"
  using assms by blast

lemma stubborn_adherence_can_fail_the_measure_even_while_it_continues:
  fixes continues warranted virtuousPerseverance :: "'a \<Rightarrow> bool"
    and stubborn :: "'a"
  assumes "continues stubborn"
    "\<not> warranted stubborn"
    "\<forall> a. virtuousPerseverance a \<longrightarrow> warranted a"
  shows "\<exists> a. continues a \<and> \<not> virtuousPerseverance a"
  using assms by blast

end
