theory Aquinas_SupplementRelativeAndAbsolutePrecedence
  imports Aquinas_SupplementWorksAndKindsOfHonor
begin

lemma an_exclusive_song_distinguishes_a_group_without_ranking_its_title_above_every_other_title:
  fixes virgin martyr :: "'kind"
    and sings :: "'kind \<Rightarrow> bool"
    and honor :: "'kind \<Rightarrow> nat"
  assumes "sings virgin \<and> \<not> sings martyr"
    "honor virgin < honor martyr"
  shows "virgin \<noteq> martyr \<and> \<not> (\<forall> k. honor k \<le> honor virgin)"
  proof -
    have n: "\<not> honor martyr \<le> honor virgin" using assms(2) by simp
    have diff: "virgin \<noteq> martyr" using assms(1) by auto
    show ?thesis using diff n by blast
  qed

lemma a_comparison_within_a_flock_reaches_absolute_precedence_only_if_its_comparison_class_is_unrestricted:
  fixes virgin :: "'kind"
    and firstInClass firstAbsolute :: "'kind \<Rightarrow> bool"
  assumes "firstInClass virgin"
    "\<not> firstAbsolute virgin"
  shows "\<not> (\<forall> k. firstInClass k \<longrightarrow> firstAbsolute k)"
  using preeminence_in_a_genus_does_not_entail_preeminence_among_all_virtues[where firstInClass=firstInClass and firstAbsolutely=firstAbsolute and virginity=virgin, OF assms] .

lemma ranking_a_combination_alongside_another_martyr_does_not_by_itself_order_every_uncombined_title:
  fixes combined marriedMartyr virginAlone :: "nat"
  assumes "combined = marriedMartyr"
    "virginAlone < combined"
  shows "virginAlone < marriedMartyr"
  using assms by auto

lemma earthly_double_honor_ranks_heavenly_titles_only_if_the_analogy_preserves_the_comparative_order:
  fixes teacher :: "'kind"
    and earthly heavenly :: "'kind \<Rightarrow> nat"
  assumes "\<forall> k. earthly k \<le> earthly teacher"
    "\<forall> x y. earthly x \<le> earthly y \<longrightarrow> heavenly x \<le> heavenly y"
  shows "\<forall> k. heavenly k \<le> heavenly teacher"
  using assms by auto

lemma overall_priority_by_the_intrinsic_severity_of_the_trial_can_coexist_with_other_conditional_maxima:
  fixes severityM severityV severityT exposureM exposureV objectM objectT :: "nat"
    and overall :: "nat \<Rightarrow> nat"
  assumes "severityV < severityM \<and> severityT < severityM"
    "exposureM < exposureV"
    "objectM < objectT"
    "\<forall> x y. x < y \<longrightarrow> overall x < overall y"
  shows "(overall severityV < overall severityM \<and> overall severityT < overall severityM) \<and> exposureM < exposureV \<and> objectM < objectT"
  using assms by auto

lemma the_joint_solution_preserves_the_precise_respect_in_which_another_title_can_excel:
  fixes m v t em ev om ot :: "nat"
    and overall :: "nat \<Rightarrow> nat"
  assumes "v < m \<and> t < m"
    "em < ev"
    "om < ot"
    "\<forall> x y. x < y \<longrightarrow> overall x < overall y"
  shows "em < ev \<and> om < ot"
  using overall_priority_by_the_intrinsic_severity_of_the_trial_can_coexist_with_other_conditional_maxima[where severityM=m and severityV=v and severityT=t and exposureM=em and exposureV=ev and objectM=om and objectT=ot and overall=overall, OF assms] by blast

lemma a_fixed_upper_bound_excludes_variation_only_if_every_recipient_attains_that_same_bound:
  fixes first second :: "'person"
    and measure :: "'person \<Rightarrow> nat"
    and endpoint :: "nat"
  assumes "measure first = endpoint"
    "measure second = endpoint"
  shows "measure first = measure second"
  using assms by auto

lemma making_the_reward_a_function_only_of_an_identical_privative_condition_would_equalize_the_two_instances:
  fixes one two :: "'person"
    and absence :: "'person \<Rightarrow> bool"
    and grade :: "bool \<Rightarrow> nat"
  assumes "absence one = absence two"
  shows "grade (absence one) = grade (absence two)"
  using assms by auto

lemma unequal_essential_rewards_would_force_unequal_added_rewards_only_if_the_added_measure_reflects_the_base_order:
  fixes baseOne baseTwo :: "nat"
    and added :: "nat \<Rightarrow> nat"
  assumes "baseOne < baseTwo"
    "\<forall> x y. x < y \<longrightarrow> added x < added y"
  shows "added baseOne < added baseTwo"
  using assms by auto

lemma the_essential_and_accidental_ranks_can_run_in_opposite_directions_for_two_witnesses:
  fixes first second :: "'person"
    and work charity :: "'person \<Rightarrow> nat"
  assumes "work second < work first"
    "charity first < charity second"
  shows "(work second < work first \<and> charity first < charity second) \<and> \<not> (\<forall> x y. work x < work y \<longrightarrow> charity x < charity y)"
  using a_difference_in_the_type_of_work_does_not_fix_its_rank_by_charity[where keepsCounsel=first and keepsPrecept=second and work=work and charity=charity, OF assms] assms by blast

lemma membership_in_one_kind_of_perfect_work_is_compatible_with_unequal_grades_in_its_instances:
  fixes one two :: "'kind"
    and inClass :: "'kind \<Rightarrow> bool"
    and grade :: "'kind \<Rightarrow> nat"
  assumes "inClass one \<and> inClass two"
    "grade one < grade two"
  shows "\<not> (\<forall> x y. inClass x \<longrightarrow> inClass y \<longrightarrow> grade x = grade y)"
  proof
    assume uniform: "\<forall>x y. inClass x \<longrightarrow> inClass y \<longrightarrow> grade x = grade y"
    have eq: "grade one = grade two" using uniform[rule_format, where x=one and y=two] assms(1) by blast
    show False using eq assms(2) by simp
  qed

lemma an_equal_boolean_absence_can_coexist_with_unequal_distance_from_its_contrary:
  fixes one two :: "'person"
    and absent :: "'person \<Rightarrow> bool"
    and distance :: "'person \<Rightarrow> nat"
  assumes "absent one = absent two"
    "distance one < distance two"
  shows "absent one = absent two \<and> distance one \<noteq> distance two"
  using assms by auto

end
