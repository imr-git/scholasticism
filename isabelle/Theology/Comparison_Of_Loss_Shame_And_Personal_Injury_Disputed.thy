theory Comparison_Of_Loss_Shame_And_Personal_Injury_Disputed
  imports Extreme_Need_Civil_Title_And_Public_Restitution_Disputed
begin

lemma the_objection_from_fraud_compares_the_same_property_loss_with_and_without_an_additional_wrong:
  fixes loss fraud :: "nat"
  assumes "0 < fraud"
  shows "loss < loss + fraud"
  using assms by arith

lemma the_objection_from_shame_needs_shame_to_rank_actions_in_the_same_order_as_moral_gravity:
  fixes shame gravity :: "'a \<Rightarrow> nat"
    and theft robbery :: "'a"
  assumes "shame robbery < shame theft"
    "\<forall> a b. shame a < shame b \<longrightarrow> gravity a < gravity b"
  shows "gravity robbery < gravity theft"
  using assms by blast

lemma ranking_by_the_number_who_could_be_affected_requires_a_principle_linking_reach_to_gravity:
  fixes reach gravity :: "'a \<Rightarrow> nat"
    and theft robbery :: "'a"
  assumes "reach robbery < reach theft"
    "\<forall> a b. reach a < reach b \<longrightarrow> gravity a < gravity b"
  shows "gravity robbery < gravity theft"
  using assms by blast

lemma the_legal_schedule_is_a_witness_to_how_the_civil_law_ranked_the_two_offenses:
  fixes penalty :: "'a \<Rightarrow> nat"
    and heavierLegalJudgment :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and theft robbery :: "'a"
  assumes "penalty theft < penalty robbery"
    "\<forall> a b. penalty a < penalty b \<longrightarrow> heavierLegalJudgment b a"
  shows "heavierLegalJudgment robbery theft"
  using assms by blast

lemma when_the_added_personal_injury_outweighs_fraud_a_common_property_loss_preserves_that_comparison:
  fixes propertyLoss fraud injury :: "nat"
  assumes "fraud < injury"
  shows "propertyLoss + fraud < propertyLoss + injury"
  using assms by arith

lemma social_admiration_can_reverse_the_order_of_felt_shame_relative_to_moral_gravity:
  fixes shame gravity :: "'a \<Rightarrow> nat"
    and one other :: "'a"
  assumes "shame one < shame other"
    "gravity other < gravity one"
  shows "\<not> (\<forall> a b. shame a < shame b \<longrightarrow> gravity a < gravity b)"
  using assms by (meson less_asym)

lemma the_number_of_possible_sufferers_and_the_severity_of_one_injury_can_rank_cases_in_opposite_orders:
  "\<exists>broad narrow :: nat \<times> nat. fst narrow < fst broad \<and> snd broad < snd narrow"
  by (rule exI[of _ "(2, 1)"], rule exI[of _ "(1, 2)"], simp)

end
