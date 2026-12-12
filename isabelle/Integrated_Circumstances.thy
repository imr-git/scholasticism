theory Integrated_Circumstances
  imports Integrated_System
begin

datatype situation = Moment real | With_Second | Apart

fun situation_world where
  "situation_world (Moment t) = world_at_time t" | "situation_world With_Second = with_second_tree"
| "situation_world Apart = separated_quantity"

text \<open>Direct supply suffices to exhibit the XXIX premises in these examples.
  The abstract system requires only the collective and common-ancestry premises.\<close>
locale immediate_supply =
  fixes W :: "'a suarez_world"
  assumes first: "world_unproduced W (w_god W)"
      and actual_producer: "produces W c x \<Longrightarrow> exists_here W c"
      and supplies: "exists_here W x \<Longrightarrow> x \<noteq> w_god W \<Longrightarrow> produces W (w_god W) x"
begin

definition collection where
  "collection S \<longleftrightarrow> S \<noteq> {} \<and> (\<forall>x\<in>S. exists_here W x) \<and> w_god W \<notin> S"

sublocale order: totality_laws W collection
proof
  fix x e show "produces W x e \<Longrightarrow> exists_here W x" by (rule actual_producer)
next
  fix S assume "S \<noteq> {}" "\<And>x. x \<in> S \<Longrightarrow> exists_here W x" "\<And>x. x \<in> S \<Longrightarrow> \<exists>c. produces W c x"
  with first show "collection S" unfolding collection_def world_unproduced_def by blast
next
  fix S assume "collection S"
  then obtain x where h: "x \<in> S" "exists_here W x" "w_god W \<notin> S" unfolding collection_def by blast
  then have "x \<noteq> w_god W" by blast
  with h supplies show "\<exists>c x. c \<notin> S \<and> x \<in> S \<and> produces W c x" by blast
qed

lemma common: "common_ancestry W"
proof -
  have "production_path W (w_god W) x" if "exists_here W x" for x
    using supplies[OF that] by (cases "x = w_god W") auto
  then show ?thesis unfolding common_ancestry_def by blast
qed
end

fun situ_origin :: "situation \<Rightarrow> (exercise + world_topic) \<Rightarrow> world_topic \<Rightarrow> bool" where
  "situ_origin (Moment t) = case_sum proceeds_from (\<lambda>_ _. False)"
| "situ_origin With_Second = case_sum (\<lambda>_ _. False) (\<lambda>k c. produces with_second_tree c k)"
| "situ_origin Apart = case_sum (\<lambda>_ _. False) (\<lambda>k c. produces separated_quantity c k)"

fun situ_occurs :: "situation \<Rightarrow> (exercise + world_topic) \<Rightarrow> bool" where
  "situ_occurs (Moment t) = case_sum (\<lambda>k. occurs k t) (\<lambda>_. False)"
| "situ_occurs With_Second = case_sum (\<lambda>_. False) (\<lambda>k. \<exists>c. produces with_second_tree c k)"
| "situ_occurs Apart = case_sum (\<lambda>_. False) (\<lambda>k. \<exists>c. produces separated_quantity c k)"

locale model_situation =
  fixes v :: situation
begin

abbreviation W where "W \<equiv> situation_world v"
lemmas worlds = world_at_time_def with_second_tree_def separated_quantity_def sample_world_def

sublocale direct_supply: immediate_supply W
  by (unfold_locales; cases v; auto simp: world_unproduced_def worlds)

sublocale comm: world_communication W "proper_cause W" "\<lambda>c x. depends_on W x c"
  by (unfold_locales; cases v; auto simp: proper_cause_def worlds)

sublocale attr: attribute_laws W "illustration W"
  by (unfold_locales; cases v; auto simp: illustration_def worlds)

sublocale scope: possible_essence "in_scope W" "can_exist W" "is_thought_construct W" "w_aggregate W"
    "w_substance W" "w_immaterial W" "w_categorized W" "can_exist W" "exists_here W" "w_god W"
  apply unfold_locales
  using sample_being.reading.god_direct sample_being.reading.god_substance sample_being.reading.god_outside_categories
    sample_being.reading.real_accident sample_being.reading.aggregate_witness
  by (cases v; auto simp: worlds intro!: exI[of _ Size])+

lemma exists_sourced_exercise:
  "(\<exists>k. P k) \<longleftrightarrow> (\<exists>e. P (Inl e)) \<or> (\<exists>x. P (Inr x))"
  by (metis sum.exhaust)

lemma actions:
  "produces W c x \<longleftrightarrow> (\<exists>k. situ_occurs v k \<and> situ_origin v k c \<and> case_sum exercise_term id k = x)"
proof (cases v)
  case (Moment t)
  then show ?thesis using efficient_iff_exercised[of t c x]
    by (auto simp: exists_sourced_exercise)
next
  case With_Second then show ?thesis by (auto simp: exists_sourced_exercise)
next
  case Apart then show ?thesis by (auto simp: exists_sourced_exercise)
qed

sublocale system: metaphysical_system W "illustration W" "proper_cause W" "\<lambda>c x. depends_on W x c"
    "situ_origin v" "case_sum exercise_term id" "situ_occurs v" presented_as_being size_aptitude
proof
  fix c x show "produces W c x \<longleftrightarrow> (\<exists>k. situ_occurs v k \<and> situ_origin v k c \<and> case_sum exercise_term id k = x)"
    by (rule actions)
next
  show "common_ancestry W" by (rule direct_supply.common)
next
  show "\<exists>p. adequate (in_scope W) (scope.covers p)"
    by (intro exI[of _ Real_Being]; cases v; simp add: adequate_def subject_matter.covers.simps worlds)
qed ((rule direct_supply.order.actual_producer; assumption) | (cases v; auto simp: worlds size_aptitude_def presented_as_being_def))+

end
end
