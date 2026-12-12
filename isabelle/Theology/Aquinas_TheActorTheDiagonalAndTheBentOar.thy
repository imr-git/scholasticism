theory Aquinas_TheActorTheDiagonalAndTheBentOar
  imports Aquinas_SocratesSittingAndTheTwoWaysAJudgmentChanges
begin

lemma the_identification_of_being_with_truth_would_leave_no_false_existent_in_the_same_respect:
  fixes existing genuine falseAsSuch :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. existing x \<longrightarrow> genuine x"
    "\<forall> x. falseAsSuch x \<longrightarrow> \<not> genuine x"
  shows "\<not> (\<exists> x. existing x \<and> falseAsSuch x)"
  using reasons_rejoinder_exposes_the_cost_of_identifying_every_existent_with_a_true_item[where existsInWorld=existing and genuine=genuine and falseInSameRespect=falseAsSuch, OF assms] .

lemma lack_of_an_intention_to_mislead_excludes_lying_but_leaves_an_unintended_error_possible:
  fixes appearance :: "'kind"
    and intendsError lies occasionsMistake :: "'kind \<Rightarrow> bool"
  assumes "\<not> intendsError appearance"
    "\<forall> x. lies x \<longrightarrow> intendsError x"
    "occasionsMistake appearance"
  shows "\<not> lies appearance \<and> \<not> (\<forall> x. occasionsMistake x \<longrightarrow> intendsError x)"
  using assms by auto

lemma imitation_of_the_divine_measure_excludes_falsity_only_under_that_comparison:
  fixes natural imitates trueForSource falseForSource :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. natural x \<longrightarrow> imitates x"
    "\<forall> x. imitates x \<longrightarrow> trueForSource x"
    "\<forall> x. trueForSource x \<longrightarrow> \<not> falseForSource x"
  shows "\<forall> x. natural x \<longrightarrow> \<not> falseForSource x"
  using assms by auto

lemma a_body_can_be_one_in_a_respect_while_failing_the_indivisibility_of_the_first_unity:
  fixes bodyItem :: "'kind"
    and trueBody hasUnity indivisible hasParts :: "'kind \<Rightarrow> bool"
  assumes "trueBody bodyItem \<and> hasUnity bodyItem \<and> hasParts bodyItem"
    "\<forall> x. hasParts x \<longrightarrow> \<not> indivisible x"
  shows "trueBody bodyItem \<and> hasUnity bodyItem \<and> \<not> indivisible bodyItem"
  using assms by auto

lemma a_failed_design_and_a_false_estimate_have_different_explanatory_subjects:
  fixes artifact naturalThing :: "'kind"
    and realizesStandard trueUnderSource misestimated :: "'kind \<Rightarrow> bool"
  assumes "\<not> realizesStandard artifact \<and> realizesStandard naturalThing \<and> misestimated naturalThing"
    "\<forall> x. trueUnderSource x \<longleftrightarrow> realizesStandard x"
  shows "\<not> trueUnderSource artifact \<and> trueUnderSource naturalThing \<and> misestimated naturalThing"
  using assms by auto

lemma the_truth_of_a_life_and_the_falsehood_of_a_fault_compare_action_with_a_norm:
  fixes disordered upright :: "'kind"
    and actualDeed dueOrder comesToLight :: "'kind \<Rightarrow> bool"
  assumes "actualDeed disordered \<and> \<not> dueOrder disordered \<and> dueOrder upright"
    "\<forall> x. dueOrder x \<longrightarrow> comesToLight x"
  shows "(actualDeed disordered \<and> \<not> dueOrder disordered) \<and> comesToLight upright"
  using assms by auto

lemma a_square_diagonal_has_no_measure_in_common_with_its_side_expressed_by_a_reduced_integer_ratio:
  fixes m n :: "nat"
  assumes "coprime m n"
  shows "m * m \<noteq> 2 * (n * n)"
  proof
  assume h: "m * m = 2 * (n * n)"
  then have em: "even (m * m)" by simp
  hence m: "even m" by simp
  then obtain k where k: "m = 2 * k" by auto
  have e: "2 * (n * n) = 2 * (2 * (k * k))" using h k by (simp add: algebra_simps)
  then have "n * n = 2 * (k * k)" by simp
  then have "even (n * n)" by simp
  then have n: "even n" by simp
  from m n have "2 dvd gcd m n" by simp
  with assms show False by simp
qed

lemma tin_or_gall_can_occasion_a_false_opinion_without_being_the_thing_it_appears_to_be:
  fixes tin :: "'person"
    and silver :: "'kind"
    and appearance nature judgmentOf :: "'person \<Rightarrow> 'kind"
    and misleading :: "'person \<Rightarrow> bool"
  assumes "appearance tin = silver"
    "nature tin \<noteq> silver"
    "judgmentOf tin = appearance tin"
    "\<forall> x. judgmentOf x \<noteq> nature x \<longrightarrow> misleading x"
  shows "judgmentOf tin \<noteq> nature tin \<and> misleading tin"
  proof -
  have h: "appearance tin \<noteq> nature tin" using assms(1,2) by auto
  show ?thesis using an_object_may_occasion_a_false_judgment[where object=tin and appearance=appearance and nature=nature and observerJudges=judgmentOf and misleading=misleading, OF h assms(3,4)] .
qed

lemma roscius_is_truly_an_actor_and_a_false_hector_on_account_of_distinct_predications:
  fixes roscius hector :: "'kind"
    and depicts :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and genuineActor :: "'kind \<Rightarrow> bool"
  assumes "depicts roscius hector \<and> roscius \<noteq> hector"
    "\<forall> a c. depicts a c \<longrightarrow> genuineActor a"
  shows "genuineActor roscius \<and> depicts roscius hector \<and> roscius \<noteq> hector"
  using assms by auto

lemma an_unintended_resemblance_can_occasion_an_error_when_taken_as_proof_of_identity:
  fixes first second :: "'person"
    and visibleFeature :: "'person \<Rightarrow> 'kind"
  assumes "visibleFeature first = visibleFeature second"
    "first \<noteq> second"
  shows "\<not> (\<forall> x y. visibleFeature x = visibleFeature y \<longrightarrow> x = y)"
  using assms by auto

lemma truth_in_relation_to_the_divine_intellect_does_not_guarantee_the_accuracy_of_a_finite_observer:
  fixes objectItem :: "'kind"
    and conforming misestimated :: "'kind \<Rightarrow> bool"
  assumes "conforming objectItem \<and> misestimated objectItem"
  shows "\<not> (\<forall> x. conforming x \<longrightarrow> \<not> misestimated x)"
  using assms by auto

lemma an_imperfect_likeness_is_insufficient_for_the_usual_disposition_to_mislead:
  fixes copyItem :: "'kind"
    and fallsShort usuallyMisleads falseByAppearance :: "'kind \<Rightarrow> bool"
  assumes "fallsShort copyItem \<and> \<not> usuallyMisleads copyItem"
    "\<forall> x. falseByAppearance x \<longrightarrow> usuallyMisleads x"
  shows "fallsShort copyItem \<and> \<not> falseByAppearance copyItem"
  using assms by auto

end
