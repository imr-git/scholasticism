theory Flattery_And_Pleasure
  imports Affability_And_Debt
begin

lemma invariable_pleasing_can_fail_the_measure_of_affability:
  fixes properAffability mustDisplease seeksOnlyPleasure :: "'a \<Rightarrow> bool"
    and correction :: "'a"
  assumes "mustDisplease correction"
    "\<forall> a. properAffability a \<longrightarrow> mustDisplease a \<longrightarrow> \<not> seeksOnlyPleasure a"
    "seeksOnlyPleasure correction"
  shows "\<not> properAffability correction"
  using assms by blast

lemma praise_of_a_wrong_can_harm_the_person_flattered:
  fixes praisesWrong confirmsInWrong opposedToCharity :: "'a \<Rightarrow> bool"
    and compliment :: "'a"
  assumes "praisesWrong compliment"
    "\<forall> a. praisesWrong a \<longrightarrow> confirmsInWrong a"
    "\<forall> a. confirmsInWrong a \<longrightarrow> opposedToCharity a"
  shows "opposedToCharity compliment"
  using assms by blast

end
