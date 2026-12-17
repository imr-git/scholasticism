theory Aquinas_TheSuccessorOfEveryCountAndTheDifferenceBetweenVisionAndComprehension
  imports Aquinas_SocratesIsHumanAndTheParticularPremiseOfChoice
begin

lemma knowing_what_exceeds_another_object_gives_knowledge_of_the_lesser_only_under_a_transfer_of_the_mode_of_knowing:
  fixes god multitude :: "'object"
    and higher :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
    and available :: "'object \<Rightarrow> bool"
  assumes "higher god multitude"
    "available god"
    "\<not> available multitude"
  shows "((\<forall> x y. higher x y \<longrightarrow> available x \<longrightarrow> available y) \<longrightarrow> available multitude) \<and> \<not> (\<forall> x y. higher x y \<longrightarrow> available x \<longrightarrow> available y)"
  using assms by blast

lemma the_number_of_sides_of_a_polygon_has_no_largest_admissible_value:
  fixes n :: "nat"
  assumes "3 \<le> n"
  shows "3 \<le> n + 1 \<and> n < n + 1 \<and> \<not> (\<forall> k. 3 \<le> k \<longrightarrow> k \<le> n)"
  proof -
  have nextCase: "3 \<le> n + 1" using assms by simp
  have larger: "\<not> n + 1 \<le> n" by simp
  have increasing: "n < n+1" by simp
  show ?thesis using nextCase larger increasing by blast
qed

lemma any_pair_of_items_can_be_present_at_one_finite_stage_without_a_single_stage_containing_them_all:
  shows "(\<forall> i j::nat. \<exists> n. i \<le> n \<and> j \<le> n) \<and> \<not> (\<exists> n::nat. \<forall> i. i \<le> n)"
  proof
  show "\<forall>i j::nat. \<exists>n. i \<le> n \<and> j \<le> n" by (metis le_add1 le_add2)
  show "\<not> (\<exists>n::nat. \<forall>i. i \<le> n)" by (metis Suc_n_not_le_n)
qed

lemma an_unbounded_range_of_possible_later_considerations_does_not_require_an_infinite_completed_stock:
  fixes stage :: "nat"
  shows "(\<forall> n::nat. \<exists> k. n \<le> k) \<and> (\<exists> n. stage < n) \<and> \<not> (\<forall> n. n \<le> stage)"
  proof -
  have nextCase: "stage < stage + 1" by simp
  show ?thesis using nextCase by (metis order_refl not_less)
qed

lemma when_a_quantitative_account_requires_a_bound_no_bounded_account_exhausts_an_unbounded_multitude:
  fixes limitOf :: "'survey \<Rightarrow> nat"
    and recorded :: "'survey \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> s n. recorded s n \<longrightarrow> n \<le> limitOf s"
  shows "\<forall> s. \<exists> n. \<not> recorded s n"
  proof
  fix s
  have bound: "recorded s (limitOf s+1) \<Longrightarrow> limitOf s+1 \<le> limitOf s" using assms by blast
  have gap: "\<not> recorded s (limitOf s+1)" using bound by (metis Suc_eq_plus1 Suc_n_not_le_n)
  show "\<exists>n. \<not> recorded s n" using gap by blast
qed

lemma each_finite_step_in_a_distinct_enumeration_leaves_a_further_step_while_the_extension_rule_holds_at_every_step:
  fixes exhausts :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. exhausts n \<longrightarrow> (\<forall> m. \<not> n < m)"
  shows "(\<forall> n::nat. \<exists> m. n < m) \<and> \<not> (\<exists> n. exhausts n)"
  proof -
  have more: "\<forall>n::nat. \<exists>m. n < m" by (meson lessI)
  have last: "\<not> (\<exists>n. exhausts n)" using potentially_unbounded_enumeration_has_no_last_stage[where beyond="\<lambda>m n::nat. n < m" and stageExhausts=exhausts, OF more assms(1)] .
  show ?thesis using more last by blast
qed

lemma distinct_habits_acquired_only_from_prior_considerations_cannot_include_a_term_beyond_every_item_so_far_considered:
  fixes attended retained :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> t k. attended t k \<longrightarrow> k \<le> t"
    "\<forall> n k. retained n k \<longrightarrow> (\<exists> t. t \<le> n \<and> attended t k)"
  shows "(\<forall> n. \<not> retained n (n+1)) \<and> \<not> (\<exists> n. \<forall> k. retained n k)"
  proof -
  have bound: "\<And>n k. retained n k \<Longrightarrow> k \<le> n" using assms le_trans by blast
  have nextCase: "\<forall>n. \<not> retained n (n+1)" using bound by (metis Suc_eq_plus1 Suc_n_not_le_n)
  show ?thesis using nextCase by blast
qed

lemma a_created_viewer_can_see_god_by_glory_while_still_lacking_comprehension:
  fixes blessed :: "'viewer"
    and created sees comprehends unlimited :: "'viewer \<Rightarrow> bool"
  assumes "created blessed \<and> sees blessed"
    "\<forall> x. created x \<longrightarrow> \<not> unlimited x"
    "\<forall> x. comprehends x \<longrightarrow> unlimited x"
  shows "(sees blessed \<and> \<not> comprehends blessed) \<and> \<not> (\<forall> x. sees x \<longrightarrow> comprehends x)"
  proof -
  have bound: "\<not> comprehends blessed" using vision_falls_short_of_comprehension[where created=created and comprehends=comprehends and unlimitedLight=unlimited, OF assms(2,3)] assms(1) by blast
  show ?thesis using bound assms(1) by blast
qed

lemma a_general_principle_can_cover_a_polygon_beyond_the_last_shape_the_learner_has_imagined:
  fixes limitCount :: "nat"
    and imagined distinctKnowledge :: "nat \<Rightarrow> bool"
  assumes "3 \<le> limitCount"
    "\<forall> n. imagined n \<longrightarrow> n \<le> limitCount"
    "\<forall> n. distinctKnowledge n \<longrightarrow> imagined n"
  shows "3 \<le> limitCount + 1 \<and> \<not> distinctKnowledge (limitCount + 1) \<and> \<not> (\<forall> n. 3 \<le> n \<longrightarrow> distinctKnowledge n)"
  proof -
  have valid: "3 \<le> limitCount + 1" using assms by simp
  have badBound: "distinctKnowledge (limitCount+1) \<Longrightarrow> limitCount+1 \<le> limitCount" using assms(2,3) by blast
  have gap: "\<not> distinctKnowledge (limitCount+1)" using badBound by (metis Suc_eq_plus1 Suc_n_not_le_n)
  show ?thesis using valid gap by blast
qed

lemma simultaneous_retention_is_consistent_with_successive_entry_and_a_finite_acquisition_boundary:
  fixes first second current :: "nat"
  assumes "first < second"
    "second \<le> current"
  shows "(first \<le> current \<and> second \<le> current \<and> first \<noteq> second) \<and> \<not> current + 1 \<le> current"
  using assms by simp

lemma a_single_abstract_predicate_can_apply_beyond_every_bound_on_the_individuals_already_encountered:
  fixes covered :: "nat \<Rightarrow> bool"
    and metAt :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> k. covered k"
    "\<forall> n k. metAt n k \<longrightarrow> k \<le> n"
  shows "\<forall> n. \<exists> k. covered k \<and> \<not> metAt n k"
  proof
  fix n
  have bound: "metAt n (n+1) \<Longrightarrow> n+1 \<le> n" using assms(2) by blast
  have h: "covered (n+1) \<and> \<not> metAt n (n+1)" using assms(1) bound by (metis Suc_eq_plus1 Suc_n_not_le_n)
  show "\<exists>k. covered k \<and> \<not> metAt n k" using h by blast
qed

end
