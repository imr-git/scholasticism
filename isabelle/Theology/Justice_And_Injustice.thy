theory Justice_And_Injustice
  imports Justice_As_Virtue
begin

lemma unjust_preference_can_apply_to_benefits_and_burdens_in_opposite_directions:
  fixes excessiveBenefit deficientBurden departsFromShare :: "'a \<Rightarrow> bool"
    and distribution :: "'a"
  assumes "excessiveBenefit distribution \<or> deficientBurden distribution"
    "\<forall> a. excessiveBenefit a \<longrightarrow> departsFromShare a"
    "\<forall> a. deficientBurden a \<longrightarrow> departsFromShare a"
  shows "departsFromShare distribution"
  using assms by blast

lemma an_unintended_unequal_outcome_can_occur_without_a_settled_unjust_choice:
  fixes unequal chosenAsUnjust actsFromUnjustHabit :: "'a \<Rightarrow> bool"
    and errorCase :: "'a"
  assumes "unequal errorCase"
    "\<not> chosenAsUnjust errorCase"
    "\<forall> a. actsFromUnjustHabit a \<longrightarrow> chosenAsUnjust a"
  shows "unequal errorCase \<and> \<not> actsFromUnjustHabit errorCase"
  using assms by blast

lemma a_voluntary_gift_beyond_a_debt_is_not_involuntary_loss:
  fixes givesExtra willing formallySuffersWrong :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "givesExtra gift"
    "willing gift"
    "\<forall> a. formallySuffersWrong a \<longrightarrow> \<not> willing a"
  shows "givesExtra gift \<and> \<not> formallySuffersWrong gift"
  using assms by blast

lemma injustice_opposes_the_neighbors_good_that_charity_wills:
  fixes unjust opposedToCharity mortalInKind :: "'a \<Rightarrow> bool"
    and harms :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and act :: "'a"
  assumes "unjust act"
    "\<forall> a. unjust a \<longrightarrow> (\<exists> p. harms a p)"
    "\<forall> a p. harms a p \<longrightarrow> opposedToCharity a"
    "\<forall> a. opposedToCharity a \<longrightarrow> mortalInKind a"
  shows "mortalInKind act"
  using assms by blast

end
