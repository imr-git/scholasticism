theory Justice_And_Derision
  imports Justice_And_Talebearing
begin

lemma an_intention_to_put_someone_to_shame_distinguishes_derision:
  fixes intendedEffect :: "'a \<Rightarrow> 'e"
    and derision detraction :: "'a"
    and shame reputationLoss :: "'e"
  assumes "intendedEffect derision = shame"
    "intendedEffect detraction = reputationLoss"
    "shame \<noteq> reputationLoss"
  shows "derision \<noteq> detraction"
  using assms by metis

lemma making_light_of_a_person_differs_from_noticing_a_small_defect:
  fixes defectSmall disregardsPerson :: "'a \<Rightarrow> bool"
    and caseInPoint :: "'a"
  assumes "defectSmall caseInPoint"
    "\<not> disregardsPerson caseInPoint"
  shows "\<not> (\<forall> a. defectSmall a \<longrightarrow> disregardsPerson a)"
  using assms by blast

end
