theory Frugality_The_Measure_Of_The_Work_And_The_Motive_Of_Display_Disputed
  imports Moral_Fear_Effects Order_Of_Ends The_Cost_Of_A_Work_The_Means_Of_Its_Maker_And_The_Affinity_With_Fortitude_Disputed
begin

lemma fitting_work_on_a_small_scale_prevents_the_quantity_alone_from_classifying_a_choice_as_mean:
  fixes cost ordinary due :: "nat"
  assumes "cost < ordinary"
    "cost = due"
  shows "cost < ordinary \<and> \<not> cost < due"
  using assms by arith

lemma careful_calculation_would_establish_moral_goodness_only_if_reason_were_used_for_a_fitting_end:
  fixes calculatesCarefully choosesDueEnd praiseworthy :: "'a \<Rightarrow> bool"
    and accounting :: "'a"
  assumes "calculatesCarefully accounting"
    "\<forall> a. calculatesCarefully a \<longrightarrow> choosesDueEnd a"
    "\<forall> a. choosesDueEnd a \<longrightarrow> praiseworthy a"
  shows "praiseworthy accounting"
  using assms by blast

lemma the_reluctance_to_spend_shared_with_illiberality_would_identify_the_vices_only_under_a_uniqueness_rule:
  fixes slowToSpend :: "'v \<Rightarrow> bool"
    and illiberality meanness :: "'v"
  assumes "slowToSpend illiberality \<and> slowToSpend meanness"
    "\<forall> v w. slowToSpend v \<longrightarrow> slowToSpend w \<longrightarrow> v = w"
  shows "illiberality = meanness"
  using assms by blast

lemma opposed_ends_in_arranging_expenditure_differentiate_the_acts_with_respect_to_praise_or_blame:
  fixes properWork savingFirst :: "'a"
    and endOf :: "'a \<Rightarrow> 'g"
    and goodGoal badGoal :: "'g \<Rightarrow> bool"
    and praisedByEnd blamedByEnd :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. praisedByEnd a \<longleftrightarrow> goodGoal (endOf a)"
    "\<forall> a. blamedByEnd a \<longleftrightarrow> badGoal (endOf a)"
    "\<forall> g. badGoal g \<longrightarrow> \<not> goodGoal g"
    "goodGoal (endOf properWork)"
    "badGoal (endOf savingFirst)"
  shows "praisedByEnd properWork \<and> blamedByEnd savingFirst \<and> properWork \<noteq> savingFirst"
  by (rule opposed_evaluations_from_the_intended_end_distinguish_the_work_in_that_respect[where a=properWork and b=savingFirst and goal=endOf and praiseworthy=goodGoal and blameworthy=badGoal and praise_from_end=praisedByEnd and blame_from_end=blamedByEnd]) (use assms in auto)+

lemma one_outlay_can_satisfy_the_smaller_work_and_fall_short_of_another_work: "\<exists>cost small_need large_need::nat. small_need \<le> cost \<and> cost < large_need"
  by (rule the_same_expense_can_be_adequate_for_one_work_and_deficient_for_another)

lemma fear_of_losing_money_can_prompt_diligent_calculation_while_distorting_the_choice_of_what_the_work_deserves:
  fixes fears regardsAsGrave calculates exaggerates judgesAccurately :: "'p \<Rightarrow> bool"
    and spender :: "'p"
  assumes "fears spender"
    "\<forall> p. fears p \<longrightarrow> regardsAsGrave p"
    "\<forall> p. regardsAsGrave p \<longrightarrow> calculates p"
    "exaggerates spender"
    "\<forall> p. exaggerates p \<longrightarrow> \<not> judgesAccurately p"
  shows "calculates spender \<and> \<not> judgesAccurately spender"
  by (rule seeking_counsel_and_judging_well[where p=spender and fears=fears and regardsAsGrave=regardsAsGrave and seeksAdvice=calculates and exaggerates=exaggerates and judgesAccurately=judgesAccurately]) (use assms in auto)+

lemma reluctance_in_ordinary_and_great_outlays_can_be_shared_while_their_objects_differ_in_difficulty:
  fixes reluctant restrictedToDifficult :: "'v \<Rightarrow> bool"
    and lessBlameworthy :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and meanness illiberality :: "'v"
  assumes "reluctant meanness \<and> reluctant illiberality"
    "restrictedToDifficult meanness"
    "\<not> restrictedToDifficult illiberality"
    "\<forall> v w. reluctant v \<longrightarrow> reluctant w \<longrightarrow> restrictedToDifficult v \<longrightarrow> \<not> restrictedToDifficult w \<longrightarrow> lessBlameworthy v w"
  shows "lessBlameworthy meanness illiberality"
  using assms by blast

lemma a_large_work_is_the_opposite_of_a_small_work_under_a_different_comparison_from_excess_and_defect_of_cost:
  fixes cost due ordinary :: "nat"
  assumes "ordinary < cost"
    "cost = due"
  shows "ordinary < cost \<and> (\<not> cost < due \<and> \<not> due < cost)"
  by (rule a_large_expenditure_can_fulfil_the_rational_mean_when_it_equals_what_the_work_calls_for[where amount=cost and due=due and ordinary=ordinary]) (use assms in auto)+

lemma overspending_on_one_work_and_underspending_on_another_do_not_amount_to_both_excesses_on_the_same_work:
  fixes cost firstNeed otherNeed :: "nat"
  assumes "firstNeed < cost"
    "cost < otherNeed"
  shows "firstNeed < otherNeed \<and> firstNeed \<noteq> otherNeed"
  using assms by arith

lemma an_end_of_public_display_would_exclude_a_vice_of_expenditure_only_if_the_further_end_exhausted_the_act_description:
  fixes seeksDisplay exceedsMeasure :: "'a \<Rightarrow> bool"
    and expense :: "'a"
  assumes "seeksDisplay expense"
    "\<forall> a. seeksDisplay a \<longrightarrow> \<not> exceedsMeasure a"
  shows "\<not> exceedsMeasure expense"
  using assms by blast

lemma the_aristotelian_mean_admits_distinct_excess_and_defect_for_one_due_expenditure:
  fixes cost due :: "nat"
  assumes "cost < due"
  shows "\<not> due < cost"
  by (rule deficient_and_wasteful_expense_are_opposite_relative_to_one_measure[where cost=cost and due=due, THEN mp, OF assms])

lemma excessive_cost_for_a_work_can_belong_to_a_smaller_project_than_a_proportionate_outlay_for_a_great_one: "\<exists>(small::nat) (great::nat) (spent_on_small::nat) (spent_on_great::nat). small < great \<and> small < spent_on_small \<and> spent_on_great = great"
  by (rule exI[of _ 2], rule exI[of _ 8], rule exI[of _ 4], rule exI[of _ 8], simp)

lemma a_spender_can_exceed_the_due_cost_on_display_and_leave_the_great_work_underprovided: "\<exists>(display_due::nat) (work_due::nat) (display_paid::nat) (work_paid::nat). display_due < display_paid \<and> work_paid < work_due \<and> display_due + work_due = display_paid + work_paid"
  by (rule exI[of _ 2], rule exI[of _ 8], rule exI[of _ 5], rule exI[of _ 5], simp)

lemma an_outlay_can_take_its_formal_disorder_from_excessive_cost_while_serving_the_end_of_vainglory:
  fixes species :: "'v \<Rightarrow> 'k"
    and forEndOf serves :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and excess vainglory :: "'v"
  assumes "forEndOf excess vainglory"
    "\<forall> v w. forEndOf v w \<longrightarrow> serves v w"
    "species excess \<noteq> species vainglory"
  shows "serves excess vainglory \<and> species excess \<noteq> species vainglory"
  by (rule a_fault_may_be_directed_toward_another_vices_end_while_remaining_distinct_in_species[where fault=excess and avarice=vainglory and species=species and forEndOf=forEndOf and daughterOf=serves]) (use assms in auto)+

end
