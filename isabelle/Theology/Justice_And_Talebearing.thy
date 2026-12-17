theory Justice_And_Talebearing
  imports Justice_And_Detraction
begin

lemma breaking_a_friendship_has_a_different_formal_end_from_damaging_a_reputation:
  fixes intendedLoss :: "'a \<Rightarrow> 'g"
    and talebearing detraction :: "'a"
    and friendship reputation :: "'g"
  assumes "intendedLoss talebearing = friendship"
    "intendedLoss detraction = reputation"
    "friendship \<noteq> reputation"
  shows "talebearing \<noteq> detraction"
  using assms by metis

lemma a_higher_estimate_of_friendship_underlies_the_comparison_of_verbal_faults:
  fixes target :: "'a \<Rightarrow> 'g"
    and better :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and division insult :: "'a"
  assumes "better (target division) (target insult)"
    "\<forall> a b. better (target a) (target b) \<longrightarrow> graver a b"
  shows "graver division insult"
  using assms by blast

end
