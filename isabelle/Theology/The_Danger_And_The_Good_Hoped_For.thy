theory The_Danger_And_The_Good_Hoped_For
  imports Why_Hope_Comes_First_Among_The_Irascible_Passions Moral_Daring The_Four_Principal_Passions Lombard_Original_And_Actual_Sin
begin

lemma the_good_hoped_for_can_explain_approach_to_a_different_object:
  fixes dares hopes :: "'p \<Rightarrow> 'o \<Rightarrow> bool" and approachesFor :: "'p \<Rightarrow> 'o \<Rightarrow> 'o \<Rightarrow> bool"
    and harmful good :: "'o \<Rightarrow> bool"
  assumes bold: "dares p danger" and harm: "harmful danger" and contrary: "\<forall>x. harmful x \<longrightarrow> \<not> good x"
    and purpose: "\<forall>x y. dares x y \<longrightarrow> (\<exists>g. approachesFor x y g)"
    and source: "\<forall>x y g. approachesFor x y g \<longrightarrow> hopes x g" and worth: "\<forall>x g. hopes x g \<longrightarrow> good g"
  shows "\<exists>g. approachesFor p danger g \<and> hopes p g \<and> good g \<and> danger \<noteq> g"
proof -
  obtain g where "approachesFor p danger g" "hopes p g"
    using daring_derives_from_hope_of_overcoming[OF bold purpose source] by blast
  then show ?thesis using worth harm contrary by blast
qed

lemma the_fear_from_which_despair_arises_need_not_persist_after_the_last_hope_of_escape_is_gone:
  fixes first last :: "'t" and fear escape fearedDifficulty despair :: "'t \<Rightarrow> bool"
  assumes "fear first \<and> fearedDifficulty first" "fearedDifficulty first \<longrightarrow> despair last"
    "\<forall>t. fear t \<longrightarrow> escape t" "\<not> escape last"
  shows "(fear first \<and> escape first) \<and> (despair last \<and> \<not> fear last) \<and> first \<noteq> last"
  using assms by blast

lemma hope_can_remain_without_daring_and_fear_without_despair_at_a_lesser_intensity:
  shows "\<exists>hoped feared dares despairs :: nat \<Rightarrow> bool.
    (\<forall>n. dares n \<longrightarrow> hoped n) \<and> (\<forall>n. despairs n \<longrightarrow> feared n) \<and>
    (hoped (1::nat) \<and> \<not> dares 1 \<and> feared 1 \<and> \<not> despairs 1) \<and> (dares 2 \<and> despairs 2)"
  apply (rule exI[of _ "\<lambda>n :: nat. 0 < n"])
  apply (rule exI[of _ "\<lambda>n :: nat. 0 < n"])
  apply (rule exI[of _ "\<lambda>n :: nat. 1 < n"])
  apply (rule exI[of _ "\<lambda>n :: nat. 1 < n"])
  by auto

lemma dependence_on_hope_leaves_daring_outside_the_four_principal_headings:
  shows "(\<exists>v t. principal v t = Hope) \<and> \<not> (\<exists>v t. principal v t = Daring) \<and> Daring \<noteq> Hope"
proof -
  note classification = the_four_headings_distinguish_repose_from_completion_within_appetitive_movement[of Daring]
  have hopeful: "principal Good Future = Hope" by simp
  have yes: "\<exists>v t. principal v t = Hope" using hopeful by blast
  have no: "\<not> (\<exists>v t. principal v t = Daring)" using classification by simp
  show ?thesis using yes no by simp
qed

lemma the_hope_that_supports_daring_can_be_hope_of_escape_without_expectation_of_victory:
  fixes hopes worthwhile :: "'g \<Rightarrow> bool"
  assumes "hopes escape" "\<not> hopes victory" "\<forall>g. hopes g \<longrightarrow> worthwhile g"
  shows "(\<exists>g. hopes g \<and> worthwhile g \<and> g \<noteq> victory) \<and> \<not> (\<forall>g. hopes g \<longrightarrow> hopes victory)"
  using assms by blast

lemma losing_the_expectation_of_success_can_separate_two_initially_similar_approaches:
  shows "\<exists>acts :: bool \<Rightarrow> bool \<Rightarrow> bool. (acts True True \<and> acts False True) \<and>
    (acts True False \<and> \<not> acts False False) \<and> \<not> (\<forall>x y. acts x True \<longrightarrow> acts y True \<longrightarrow> (acts x False \<longleftrightarrow> acts y False))"
  apply (rule exI[of _ "\<lambda>forGood favorable :: bool. forGood \<or> favorable"])
  by auto
lemma the_good_presupposed_by_a_privation_need_not_be_present_where_it_is_due:
  fixes corrupt :: "'s \<Rightarrow> bool" and due absent :: "'s \<Rightarrow> 'g \<Rightarrow> bool"
  assumes wound: "corrupt injured" and privation: "\<forall>s. corrupt s \<longrightarrow> (\<exists>g. due s g \<and> absent s g)"
    and capacity: "\<forall>g. \<not> due inapt g" and missing: "\<forall>g. absent inapt g"
  shows "\<exists>g. (due injured g \<and> absent injured g) \<and> (absent inapt g \<and> \<not> corrupt inapt) \<and> injured \<noteq> inapt"
proof -
  have distinction: "\<not> corrupt inapt"
    using corruption_requires_a_good_of_the_subject[OF privation] capacity by blast
  show ?thesis using distinction wound privation missing by blast
qed


lemma the_priority_of_despair_by_object_and_of_fear_in_avoidance_require_distinct_orders:
  shows "(order_of_generation Hope < order_of_generation Despair \<and> order_of_generation Despair < order_of_generation Fear) \<and>
    (\<exists>avoidance :: passion \<Rightarrow> nat. avoidance Fear < avoidance Despair) \<and>
    \<not> (\<exists>rank :: passion \<Rightarrow> nat. rank Despair < rank Fear \<and> rank Fear < rank Despair)"
proof -
  have prior: "order_of_generation Hope < order_of_generation Despair"
    using the_good_and_evil_pairs_refine_the_six_stages_in_the_order_of_generation by blast
  have objects: "order_of_generation Despair < order_of_generation Fear"
    by (simp add: order_of_generation_def within_pair_def)
  have avoidance: "\<exists>r :: passion \<Rightarrow> nat. r Fear < r Despair"
    by (rule exI[of _ "\<lambda>p. if p = Fear then (0::nat) else 1"], simp)
  have incompatible: "\<not> (\<exists>r :: passion \<Rightarrow> nat. r Despair < r Fear \<and> r Fear < r Despair)"
    using less_asym by blast
  show ?thesis using prior objects avoidance incompatible by blast
qed

end
