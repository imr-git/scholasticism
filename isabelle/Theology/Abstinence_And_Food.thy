theory Abstinence_And_Food
  imports Moral_Beauty_And_Honor
begin

lemma reducing_food_is_insufficient_for_abstinence_as_a_virtue:
  fixes reducesFood fittingToNeed virtuousAbstinence :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "reducesFood omission"
    "\<not> fittingToNeed omission"
    "\<forall> a. virtuousAbstinence a \<longrightarrow> fittingToNeed a"
  shows "\<not> (\<forall> a. reducesFood a \<longrightarrow> virtuousAbstinence a)"
  using assms by blast

lemma necessity_and_pleasure_of_food_ground_a_distinct_problem_of_moderation:
  fixes necessaryForLife attractive createsDistinctDifficulty :: "'g \<Rightarrow> bool"
    and food :: "'g"
  assumes "necessaryForLife food"
    "attractive food"
    "\<forall> g. necessaryForLife g \<longrightarrow> attractive g \<longrightarrow> createsDistinctDifficulty g"
  shows "createsDistinctDifficulty food"
  using assms by blast

end
