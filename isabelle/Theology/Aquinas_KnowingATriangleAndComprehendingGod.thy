theory Aquinas_KnowingATriangleAndComprehendingGod
  imports Aquinas_TheLightOfGloryAndDegreesOfVision
begin

lemma pauls_race_would_yield_strict_comprehension_if_both_uses_of_apprehending_were_equivalent:
  fixes paul :: "'person"
    and pursues attains comprehends :: "'person \<Rightarrow> bool"
  assumes "pursues paul"
    "\<forall> p. pursues p \<longrightarrow> attains p"
    "\<forall> p. attains p \<longrightarrow> comprehends p"
  shows "\<exists> p. attains p \<and> comprehends p"
  using assms by auto

lemma simplicity_rules_out_an_unseen_part_but_the_objection_adds_a_criterion_of_comprehension:
  fixes blessed :: "'person"
    and sees noPartHidden graspsFully :: "'person \<Rightarrow> bool"
  assumes "sees blessed"
    "\<forall> p. sees p \<longrightarrow> noPartHidden p"
    "\<forall> p. noPartHidden p \<longrightarrow> graspsFully p"
  shows "graspsFully blessed"
  using assms by auto

lemma the_objector_offers_two_different_explanations_of_seeing_totally:
  fixes objectReading subjectReading trueToObject usesFullPower comprehends :: "bool"
  assumes "objectReading \<or> subjectReading"
    "objectReading \<longrightarrow> trueToObject"
    "subjectReading \<longrightarrow> usesFullPower"
    "trueToObject \<longrightarrow> comprehends"
    "usesFullPower \<longrightarrow> comprehends"
  shows "comprehends"
  using assms by auto

lemma jeremiahs_language_excludes_a_created_counterexample_on_the_reading_of_incomprehensible_in_thought:
  fixes created thinks comprehends :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. comprehends p \<longrightarrow> thinks p"
    "\<forall> p. created p \<longrightarrow> thinks p \<longrightarrow> \<not> comprehends p"
  shows "\<not> (\<exists> p. created p \<and> comprehends p)"
  using assms by auto

lemma the_parallel_through_a_triangle_vertex_gives_the_angle_sum_by_substitution:
  fixes alpha beta gamma alternate corresponding exterior right :: "'kind"
    and join :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'kind"
  assumes "alternate = alpha \<and> corresponding = beta"
    "exterior = join alternate corresponding"
    "join exterior gamma = join right right"
  shows "exterior = join alpha beta \<and> join (join alpha beta) gamma = join right right"
  using assms by auto

lemma the_same_euclidean_proposition_can_be_proved_by_one_and_believed_on_testimony_by_another:
  fixes geometer learner :: "'person"
    and sumClaim :: "'kind"
    and knowsContent demonstrates onlyTestimony comprehends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "demonstrates geometer sumClaim"
    "knowsContent learner sumClaim \<and> onlyTestimony learner sumClaim"
    "\<forall> p k. comprehends p k \<longrightarrow> (\<exists> q. demonstrates q k) \<longrightarrow> \<not> onlyTestimony p k"
  shows "knowsContent learner sumClaim \<and> \<not> comprehends learner sumClaim"
  using assms by auto

lemma finite_participation_in_glory_limits_adequacy_even_when_the_unbounded_object_is_attained:
  fixes blessed :: "'person"
    and created sees comprehends unlimitedLight :: "'person \<Rightarrow> bool"
  assumes "created blessed \<and> sees blessed"
    "\<forall> p. created p \<longrightarrow> \<not> unlimitedLight p"
    "\<forall> p. comprehends p \<longrightarrow> unlimitedLight p"
  shows "sees blessed \<and> \<not> comprehends blessed"
  using vision_falls_short_of_comprehension[OF assms(2,3)] assms(1) by blast

lemma the_blessed_attain_see_and_enjoy_the_end_while_their_finite_measure_excludes_strict_containment:
  fixes p :: "'person"
    and sees present lasting finalGood holds enjoys finite enclosesInfinite :: "'person \<Rightarrow> bool"
  assumes "sees p \<and> present p \<and> lasting p \<and> finalGood p \<and> finite p"
    "\<forall> x. sees x \<longrightarrow> present x \<longrightarrow> lasting x \<longrightarrow> holds x"
    "\<forall> x. holds x \<longrightarrow> finalGood x \<longrightarrow> enjoys x"
    "\<forall> x. finite x \<longrightarrow> \<not> enclosesInfinite x"
  shows "sees p \<and> holds p \<and> enjoys p \<and> \<not> enclosesInfinite p"
  using assms by auto

lemma a_judgment_can_include_its_subject_predicate_and_composition_and_still_fall_short_of_demonstration:
  fixes learner :: "'person"
    and seesSubject seesPredicate seesCombination proves comprehends :: "'person \<Rightarrow> bool"
  assumes "seesSubject learner \<and> seesPredicate learner \<and> seesCombination learner"
    "\<not> proves learner"
    "\<forall> p. comprehends p \<longrightarrow> proves p"
  shows "(seesSubject learner \<and> seesPredicate learner \<and> seesCombination learner) \<and> \<not> comprehends learner"
  using assms by auto

lemma knowing_that_a_demonstration_exists_does_not_amount_to_having_the_demonstration:
  fixes learner :: "'person"
    and claim :: "'kind"
    and demonstrable :: "'kind \<Rightarrow> bool"
    and recognizes proves :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "demonstrable claim"
    "recognizes learner claim"
    "\<not> proves learner claim"
  shows "(\<exists> k. demonstrable k \<and> recognizes learner k) \<and> \<not> (\<forall> k. demonstrable k \<longrightarrow> recognizes learner k \<longrightarrow> proves learner k)"
  using assms by auto

end
