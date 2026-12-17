theory Scale_And_Proportion
  imports Magnificence_And_Expense
begin

lemma the_same_expense_can_be_adequate_for_one_work_and_deficient_for_another:
  "\<exists>cost smallNeed largeNeed :: nat. smallNeed \<le> cost \<and> cost < largeNeed"
  by (intro exI[where x=5] exI[where x=4] exI[where x=7]) simp

lemma deficient_and_wasteful_expense_are_opposite_relative_to_one_measure:
  fixes cost due :: nat
  shows "cost < due \<longrightarrow> \<not> due < cost" by arith

end
