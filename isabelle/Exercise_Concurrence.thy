theory Exercise_Concurrence
  imports Core_Residuals
begin

definition act_concurrence where
  "act_concurrence g origin exercised \<longleftrightarrow>
   (\<forall>k c. exercised k \<longrightarrow> origin k c \<longrightarrow> c \<noteq> g \<longrightarrow> origin k g)"

definition secondary_products_covered where
  "secondary_products_covered W \<longleftrightarrow>
   (\<forall>c x. c \<noteq> w_god W \<longrightarrow> produces W c x \<longrightarrow> produces W (w_god W) x)"

definition edge_exercised where "edge_exercised W k \<longleftrightarrow> produces W (fst k) (snd k)"

definition edge_origin where
  "edge_origin W joint k c \<longleftrightarrow>
   c = fst k \<or> (joint \<and> c = w_god W \<and> produces W (w_god W) (snd k))"

lemma edge_exercises_realize:
  "produces W c x \<longleftrightarrow> (\<exists>k. edge_exercised W k \<and> edge_origin W joint k c \<and> snd k = x)"
proof
  assume "produces W c x"
  then show "\<exists>k. edge_exercised W k \<and> edge_origin W joint k c \<and> snd k = x"
    by (intro exI[of _ "(c,x)"]) (simp add: edge_exercised_def edge_origin_def)
next
  assume "\<exists>k. edge_exercised W k \<and> edge_origin W joint k c \<and> snd k = x"
  then show "produces W c x" unfolding edge_exercised_def edge_origin_def by auto
qed

lemma joined_concurrence_iff:
  "act_concurrence (w_god W) (edge_origin W True) (edge_exercised W) \<longleftrightarrow> secondary_products_covered W"
  unfolding act_concurrence_def secondary_products_covered_def edge_origin_def edge_exercised_def
  by auto

lemma separate_concurrence_iff:
  "act_concurrence (w_god W) (edge_origin W False) (edge_exercised W) \<longleftrightarrow>
   (\<forall>c x. produces W c x \<longrightarrow> c = w_god W)"
  unfolding act_concurrence_def edge_origin_def edge_exercised_def
  by auto

context metaphysical_system
begin

lemma distinct_mode_requires_distinct_exercise:
  assumes mode_differs: "m \<noteq> dst k" and produced_mode: "produces W (w_god W) m"
  shows "\<exists>j. j \<noteq> k \<and> exercise_at j \<and> origin j (w_god W) \<and> dst j = m"
proof -
  obtain j where act: "exercise_at j" "origin j (w_god W)" "dst j = m"
    using realizes[of "w_god W" m] produced_mode by blast
  have "j \<noteq> k" using act(3) mode_differs by auto
  then show ?thesis using act by blast
qed

lemma concurrence_requires_coverage:
  assumes "act_concurrence (w_god W) origin exercise_at"
  shows "secondary_products_covered W"
  using assms realizes unfolding act_concurrence_def secondary_products_covered_def by metis

lemma concurrence_in_absence_of_secondary_production:
  assumes "\<forall>c x. produces W c x \<longrightarrow> c = w_god W"
  shows "act_concurrence (w_god W) origin exercise_at"
  using assms realizes unfolding act_concurrence_def by metis

end

abbreviation paired_system where
  "paired_system W origin dst exercised \<equiv>
   metaphysical_system W (expansion_attributes W) (proper_cause W) (proper_cause W)
      origin dst exercised (is_thought_construct W) (is_borne_by W)"

context world_basis
begin

lemma edge_exercise_system: "paired_system W (edge_origin W joint) snd (edge_exercised W)"
  apply unfold_locales
  apply (rule edge_exercises_realize)
  apply (rule expansion.common)
  apply (rule expansion.catalogue)
  apply (rule expansion.aptitude_real, assumption)
  apply (rule expansion.intelligibility, assumption)
  apply (rule expansion.first_actual)
  apply (rule expansion.first_unproducible)
  apply (rule expansion.production, assumption)
  apply (rule expansion.intentional)
  apply (rule expansion.inherent, assumption)
  apply (rule expansion.support, assumption)
  by (rule expansion.actual_producer, assumption)

lemma coverage_iff_direct_production:
  "secondary_products_covered W \<longleftrightarrow> (\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> produces W (w_god W) x)"
proof
  assume cover: "secondary_products_covered W"
  show "\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> produces W (w_god W) x"
  proof (intro allI impI)
    fix x assume "exists_here W x" "x \<noteq> w_god W"
    then obtain c where "produces W c x" using expansion.being.actual_creature_has_cause by blast
    with cover show "produces W (w_god W) x" unfolding secondary_products_covered_def by metis
  qed
next
  assume direct: "\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> produces W (w_god W) x"
  show "secondary_products_covered W" unfolding secondary_products_covered_def
    using direct endpoints source_unproducible by metis
qed

theorem admits_concurrence_iff_direct:
  "(\<exists>origin :: ('a \<times> 'a) \<Rightarrow> 'a \<Rightarrow> bool.
     paired_system W origin snd (edge_exercised W) \<and>
     act_concurrence (w_god W) origin (edge_exercised W)) \<longleftrightarrow>
   (\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> produces W (w_god W) x)"
proof -
  have necessary: "\<And>origin :: ('a \<times> 'a) \<Rightarrow> 'a \<Rightarrow> bool.
      paired_system W origin snd (edge_exercised W) \<Longrightarrow>
      act_concurrence (w_god W) origin (edge_exercised W) \<Longrightarrow> secondary_products_covered W"
    by (rule metaphysical_system.concurrence_requires_coverage)
  show ?thesis
  proof
    assume "\<exists>origin :: ('a \<times> 'a) \<Rightarrow> 'a \<Rightarrow> bool.
        paired_system W origin snd (edge_exercised W) \<and>
        act_concurrence (w_god W) origin (edge_exercised W)"
    then obtain origin :: "('a \<times> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
        system: "paired_system W origin snd (edge_exercised W)"
        and concurs: "act_concurrence (w_god W) origin (edge_exercised W)" by blast
    show "\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> produces W (w_god W) x"
      by (rule coverage_iff_direct_production[THEN iffD1], rule necessary[OF system concurs])
  next
    assume directs: "\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> produces W (w_god W) x"
    show "\<exists>origin :: ('a \<times> 'a) \<Rightarrow> 'a \<Rightarrow> bool.
        paired_system W origin snd (edge_exercised W) \<and>
        act_concurrence (w_god W) origin (edge_exercised W)"
      by (intro exI[of _ "edge_origin W True"] conjI edge_exercise_system,
          rule joined_concurrence_iff[THEN iffD2], rule coverage_iff_direct_production[THEN iffD2, OF directs])
  qed
qed

theorem forces_concurrence_iff_no_secondary_production:
  "(\<forall>origin :: ('a \<times> 'a) \<Rightarrow> 'a \<Rightarrow> bool. \<forall>dst exercised.
      paired_system W origin dst exercised \<longrightarrow> act_concurrence (w_god W) origin exercised)
   \<longleftrightarrow> (\<forall>c x. produces W c x \<longrightarrow> c = w_god W)"
proof
  assume every: "\<forall>origin :: ('a \<times> 'a) \<Rightarrow> 'a \<Rightarrow> bool. \<forall>dst exercised.
    paired_system W origin dst exercised \<longrightarrow> act_concurrence (w_god W) origin exercised"
  have sep: "act_concurrence (w_god W) (edge_origin W False) (edge_exercised W)"
    by (rule every[rule_format, of "edge_origin W False" snd "edge_exercised W", OF edge_exercise_system])
  show "\<forall>c x. produces W c x \<longrightarrow> c = w_god W" by (rule separate_concurrence_iff[THEN iffD1, OF sep])
next
  assume no_secondary: "\<forall>c x. produces W c x \<longrightarrow> c = w_god W"
  show "\<forall>origin :: ('a \<times> 'a) \<Rightarrow> 'a \<Rightarrow> bool. \<forall>dst exercised.
    paired_system W origin dst exercised \<longrightarrow> act_concurrence (w_god W) origin exercised"
    by (intro allI impI, rule metaphysical_system.concurrence_in_absence_of_secondary_production[OF _ no_secondary], assumption)
qed

end

theorem same_orchard_opposite_concurrence:
  "paired_system sample_world (edge_origin sample_world True) snd (edge_exercised sample_world) \<and>
   paired_system sample_world (edge_origin sample_world False) snd (edge_exercised sample_world) \<and>
   (\<forall>x. exists_here sample_world x \<longrightarrow> x \<noteq> First \<longrightarrow> produces sample_world First x) \<and>
   edge_exercised sample_world (Tree,Fruit) \<and>
   act_concurrence First (edge_origin sample_world True) (edge_exercised sample_world) \<and>
   \<not> act_concurrence First (edge_origin sample_world False) (edge_exercised sample_world)"
proof -
  interpret b: world_basis sample_world using sample_system.world_basis_necessary .
  have g: "First = w_god sample_world" by (simp add: sample_world_def)
  have direct: "\<forall>x. exists_here sample_world x \<longrightarrow> x \<noteq> First \<longrightarrow> produces sample_world First x"
    by (auto simp: sample_world_def)
  have tree: "edge_exercised sample_world (Tree,Fruit)" and witness: "produces sample_world Tree Fruit"
    by (simp_all add: edge_exercised_def sample_world_def)
  have covered: "secondary_products_covered sample_world"
    using b.coverage_iff_direct_production direct g by metis
  have together: "act_concurrence First (edge_origin sample_world True) (edge_exercised sample_world)"
    unfolding g using joined_concurrence_iff[of sample_world] covered by blast
  have apart: "\<not> act_concurrence First (edge_origin sample_world False) (edge_exercised sample_world)"
    unfolding g separate_concurrence_iff
  proof
    assume all: "\<forall>c x. produces sample_world c x \<longrightarrow> c = w_god sample_world"
    have "Tree = w_god sample_world" by (rule all[rule_format, OF witness])
    then show False by (simp add: sample_world_def)
  qed
  show ?thesis
    apply (rule conjI[OF b.edge_exercise_system[of True]])
    apply (rule conjI[OF b.edge_exercise_system[of False]])
    apply (rule conjI[OF direct])
    apply (rule conjI[OF tree])
    by (rule conjI[OF together apart])
qed

end
