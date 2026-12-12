theory Moral_Effects_Of_Law
  imports Moral_Kinds_Of_Law
begin

lemma relative_fitness_for_a_regime_falls_short_of_unqualified_goodness:
  fixes fitsRegime trueEnd absolutelyGood :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "fitsRegime a"
    "\<not> trueEnd a"
    "\<forall> x. absolutelyGood x \<longrightarrow> trueEnd x"
  shows "fitsRegime a \<and> \<not> absolutelyGood a"
  using assms by blast

lemma the_objects_of_prescription_explain_three_effects_of_law:
  fixes good evil indifferent commands prohibits permits :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "good a \<or> evil a \<or> indifferent a"
    "\<forall> x. good x \<longrightarrow> commands x"
    "\<forall> x. evil x \<longrightarrow> prohibits x"
    "\<forall> x. indifferent x \<longrightarrow> permits x"
  shows "commands a \<or> prohibits a \<or> permits a"
  using assms by blast

end
