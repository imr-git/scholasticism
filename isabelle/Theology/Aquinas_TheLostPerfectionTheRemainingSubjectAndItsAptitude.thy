theory Aquinas_TheLostPerfectionTheRemainingSubjectAndItsAptitude
  imports Aquinas_TheGoodSubjectAndTheGoodOfWhichItIsDeprived
begin

lemma an_opposite_excludes_the_good_to_which_it_is_opposed_but_needs_a_universal_opposition_to_exclude_every_good:
  fixes sight nature :: "'kind"
    and good present opposes :: "'kind \<Rightarrow> bool"
  assumes "(good sight \<and> opposes sight) \<and> (good nature \<and> present nature)"
    "\<forall> x. opposes x \<longrightarrow> \<not> present x"
  shows "(\<not> present sight \<and> present nature) \<and> \<not> (\<forall> x. good x \<longrightarrow> opposes x)"
  using assms by blast

lemma harm_to_one_good_implies_equal_harm_to_all_only_if_goodness_fixes_susceptibility_to_that_harm:
  fixes faculty bearer :: "'kind"
    and good lost :: "'kind \<Rightarrow> bool"
  assumes "(good faculty \<and> lost faculty) \<and> (good bearer \<and> \<not> lost bearer)"
  shows "faculty \<noteq> bearer \<and> \<not> (\<forall> x y. good x \<longrightarrow> good y \<longrightarrow> lost x \<longrightarrow> lost y)"
  using assms by metis

lemma a_finite_stock_cannot_lose_at_least_one_fixed_unit_at_every_stage_forever:
  fixes stock :: "nat \<Rightarrow> nat"
  shows "\<not> (\<forall> n. stock (n + 1) + 1 \<le> stock n)"
  proof
    assume spend: "\<forall>n. stock (n + 1) + 1 \<le> stock n"
    have step: "stock (Suc n) + 1 \<le> stock n" for n using spend[rule_format,of n] by simp
    have bound: "stock n + n \<le> stock 0" for n
    proof (induction n)
      case 0 then show ?case by simp
    next
      case (Suc n) with step[of n] show ?case by linarith
    qed
    from bound[of "stock 0 + 1"] show False by linarith
  qed

lemma once_the_subject_of_corruption_is_wholly_gone_there_is_no_remaining_corruption_of_that_subject:
  fixes creature :: "'person"
    and last :: "'kind"
    and existsAt corruptAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> existsAt creature last"
    "\<forall> p t. corruptAt p t \<longrightarrow> existsAt p t"
  shows "\<not> corruptAt creature last \<and> \<not> (\<exists> p t. corruptAt p t \<and> \<not> existsAt p t)"
  using assms by blast

lemma the_opposed_act_the_substance_and_its_aptitude_are_three_distinct_targets_of_loss:
  fixes light air aptitude :: "'kind"
    and before after :: "'kind \<Rightarrow> nat"
  assumes "0 < before light \<and> after light = 0"
    "before air = after air \<and> 0 < after air"
    "0 < after aptitude \<and> after aptitude < before aptitude"
  shows "(light \<noteq> air \<and> light \<noteq> aptitude) \<and> air \<noteq> aptitude"
  using assms by (auto; metis less_irrefl less_numeral_extra(3))

lemma a_bound_on_the_strength_of_an_obstruction_and_unboundedly_many_obstructions_require_different_accounts:
  fixes rooted :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. rooted n"
  shows "(\<forall> n. rooted n \<and> (\<exists> m. n < m \<and> rooted m)) \<and> \<not> (\<exists> k. \<forall> m. rooted m \<longrightarrow> m \<le> k)"
  proof -
    have more: "\<exists>m. n < m \<and> rooted m" for n using assms by (intro exI[of _ "Suc n"]; simp)
    have no: "\<not> (\<exists>k. \<forall>m. rooted m \<longrightarrow> m \<le> k)"
    proof
      assume "\<exists>k. \<forall>m. rooted m \<longrightarrow> m \<le> k" then obtain k where k: "\<forall>m. rooted m \<longrightarrow> m \<le> k" by blast
      from k[rule_format,of "Suc k"] assms show False by simp
    qed
    show ?thesis using no more assms by blast
  qed

lemma successive_obstacles_to_receiving_grace_do_not_remove_the_souls_natural_capacity_while_its_subject_remains:
  fixes soul :: "'person"
    and now :: "'kind"
    and rational receptive obstructed inGrace :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t. rational soul t"
    "\<forall> p t. rational p t \<longrightarrow> receptive p t"
    "obstructed soul now \<and> \<not> inGrace soul now"
  shows "(\<forall> t. receptive soul t) \<and> ((obstructed soul now \<and> receptive soul now) \<and> \<not> (\<forall> p t. receptive p t \<longrightarrow> inGrace p t))"
  using assms by blast

lemma destroying_the_opposed_perfection_leaves_open_the_survival_of_another_good_of_the_same_bearer:
  fixes sight life :: "'kind"
    and good held :: "'kind \<Rightarrow> bool"
  assumes "good sight \<and> \<not> held sight"
    "good life \<and> held life"
  shows "(\<exists> x. good x \<and> \<not> held x) \<and> \<not> (\<forall> x. good x \<longrightarrow> \<not> held x)"
  using assms by blast

lemma one_aptitude_can_remain_as_rooted_in_its_subject_and_diminish_in_relation_to_its_act:
  fixes capacity :: "'kind"
    and rooted exercised impeded :: "'kind \<Rightarrow> bool"
  assumes "rooted capacity"
    "impeded capacity"
    "\<forall> x. impeded x \<longrightarrow> \<not> exercised x"
  shows "(rooted capacity \<and> \<not> exercised capacity) \<and> \<not> (\<forall> x. rooted x \<longrightarrow> exercised x)"
  using assms by blast

lemma halving_makes_each_successive_positive_cut_smaller_which_is_not_required_of_successive_faults:
  fixes firstCut secondCut laterFault earlierFault :: "nat"
  assumes "firstCut = secondCut + secondCut"
    "0 < secondCut"
    "earlierFault \<le> laterFault"
  shows "secondCut < firstCut \<and> \<not> (firstCut = earlierFault \<and> secondCut = laterFault)"
  using assms by arith

end
