theory Core_Residuals
  imports Metaphysics
begin

context world_basis
begin

lemma actual_and_unproducible_source: "exists_here W (w_god W) \<and> \<not> w_producible W (w_god W)"
  using source_actual source_unproducible by blast

lemma actual_and_absent_of_basis: "\<exists>a b. exists_here W a \<and> \<not> exists_here W b"
  using aggregate actual_real scope source_actual unfolding adequate_def by blast

lemma producible_actual_has_producer: "w_producible W x \<Longrightarrow> exists_here W x \<Longrightarrow> \<exists>c. produces W c x"
  using expansion.being.actual_creature_has_cause source_unproducible by metis

lemma direct_source_iff_root_step:
  "(\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> produces W (w_god W) x) \<longleftrightarrow>
   (\<forall>r x y. world_unproduced W r \<longrightarrow> produces W r x \<longrightarrow> produces W x y \<longrightarrow> produces W r y)"
proof
  assume direct_edges: "\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> produces W (w_god W) x"
  show "\<forall>r x y. world_unproduced W r \<longrightarrow> produces W r x \<longrightarrow> produces W x y \<longrightarrow> produces W r y"
  proof (intro allI impI)
    fix r x y assume hr: "world_unproduced W r" and rx: "produces W r x" and xy: "produces W x y"
    have "r = w_god W" using expansion.source_identification endpoints[OF rx] hr by blast
    moreover have "y \<noteq> w_god W" using endpoints[OF xy] source_unproducible by auto
    ultimately show "produces W r y" using direct_edges endpoints[OF xy] by blast
  qed
next
  assume steps: "\<forall>r x y. world_unproduced W r \<longrightarrow> produces W r x \<longrightarrow> produces W x y \<longrightarrow> produces W r y"
  have root: "world_unproduced W (w_god W)" using expansion.source_identification source_actual by blast
  have reach: "\<And>x. production_path W (w_god W) x \<longleftrightarrow> w_god W = x \<or> produces W (w_god W) x"
    by (rule path_iff_direct_from) (use steps root in blast)
  show "\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> produces W (w_god W) x"
  proof (intro allI impI)
    fix x assume hx: "exists_here W x" and other: "x \<noteq> w_god W"
    have path: "production_path W (w_god W) x" using expansion.source_identification hx by blast
    show "produces W (w_god W) x" using path reach[of x] other by auto
  qed
qed
end

datatype residual_topic = RSource | RMiddle | RTerm | RHeap

lemma residual_all: "(\<forall>x::residual_topic. P x) \<longleftrightarrow> P RSource \<and> P RMiddle \<and> P RTerm \<and> P RHeap"
  by (metis residual_topic.exhaust)
lemma residual_ex: "(\<exists>x::residual_topic. P x) \<longleftrightarrow> P RSource \<or> P RMiddle \<or> P RTerm \<or> P RHeap"
  by (metis residual_topic.exhaust)

definition res_edge where "res_edge d a x \<longleftrightarrow>
    (a = RSource \<and> x = RMiddle) \<or> (a = RMiddle \<and> x = RTerm) \<or> (d \<and> a = RSource \<and> x = RTerm)"
definition res_support where "res_support i b a x \<longleftrightarrow>
    (\<not> i \<and> a = RMiddle \<and> x = RSource) \<or> (b \<and> a = RMiddle \<and> x = RTerm)"
definition res_end where "res_end f a x \<longleftrightarrow> f \<and> a = RSource \<and> (x = RMiddle \<or> x = RTerm)"
definition residual_world :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> residual_topic suarez_world" where
  "residual_world d f i m b = \<lparr>
    w_actual = (\<lambda>x. x \<noteq> RHeap), w_real = (\<lambda>x. x \<noteq> RHeap),
    w_substance = (\<lambda>x. x = RSource \<or> x = RMiddle), w_immaterial = (\<lambda>x. m \<and> x = RSource),
    w_categorized = (\<lambda>_. False), w_reason = (\<lambda>_. False), w_aggregate = (\<lambda>x. x = RHeap),
    w_direct = (\<lambda>x. x \<noteq> RHeap), w_producible = (\<lambda>x. x = RMiddle \<or> x = RTerm),
    w_intelligible = (\<lambda>x. x = RMiddle \<or> x = RTerm), w_god = RSource,
    w_material = res_support i b, w_formal = (\<lambda>_ _. False), w_efficient = res_edge d,
    w_final = res_end f, w_inheres = (\<lambda>x a. b \<and> x = RTerm \<and> a = RMiddle),
    w_depends = (\<lambda>x a. res_support i b a x \<or> res_edge d a x \<or> res_end f a x) \<rparr>"

lemma residual_basis: "world_basis (residual_world d f i m b)"
proof -
  let ?W = "residual_world d f i m b"
  have first: "produces ?W RSource RMiddle" and second: "produces ?W RMiddle RTerm"
    by (simp_all add: residual_world_def res_edge_def)
  have one: "production_path ?W RSource RMiddle" using first by (rule r_into_rtranclp)
  have two: "production_path ?W RSource RTerm" using one second by (rule rtranclp.rtrancl_into_rtrancl)
  have reaches: "\<And>x. x \<noteq> RHeap \<Longrightarrow> production_path ?W RSource x"
    by (case_tac x) (simp_all add: one two)
  have ancestor: "common_ancestry ?W"
    unfolding common_ancestry_def by (intro allI impI exI[of _ RSource] conjI; rule reaches; simp add: residual_world_def)
  show ?thesis unfolding world_basis_def
    using ancestor by (simp add: adequate_def residual_world_def proper_cause_def res_support_def
      res_edge_def residual_all residual_ex)
qed

theorem joint_extension_choices:
  fixes direct finality independent immaterial borne unity knowledge fitting bearer :: bool
  shows "\<exists>(W::residual_topic suarez_world) (A::residual_topic world_attributes). world_basis W \<and>
    ((\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> produces W (w_god W) x) \<longleftrightarrow> direct) \<and>
    ((\<forall>c x. produces W c x \<longrightarrow> (\<exists>e. is_end_for W e x)) \<longleftrightarrow> finality) \<and>
    ((\<not> (\<exists>c. materially_supports W c (w_god W) \<or> gives_form_to W c (w_god W))) \<longleftrightarrow> independent) \<and>
    (w_immaterial W (w_god W) \<longleftrightarrow> immaterial) \<and> ((\<exists>x s. is_borne_by W x s) \<longleftrightarrow> borne) \<and>
    ((\<forall>x. exists_here W x \<longrightarrow> \<not> attr_divided A x) \<longleftrightarrow> unity) \<and>
    ((\<forall>x. exists_here W x \<longrightarrow> (\<exists>k. attr_representable A x k)) \<longleftrightarrow> knowledge) \<and>
    ((\<forall>x. exists_here W x \<longrightarrow> (\<exists>p. attr_fitting A x p)) \<longleftrightarrow> fitting) \<and>
    ((\<forall>x p. attr_fitting A x p \<longrightarrow> exists_here W x) \<longleftrightarrow> bearer)"
proof -
  let ?W = "residual_world direct finality independent immaterial borne"
  have hp: "exists_here ?W RSource" and ha: "\<not> exists_here ?W RHeap" by (simp_all add: residual_world_def)
  let ?A = "(expansion_attributes ?W)\<lparr>attr_divided := (\<lambda>_. \<not> unity),
    attr_representable := (\<lambda>_ _. knowledge),
    attr_fitting := (\<lambda>x _. (exists_here ?W x \<and> fitting) \<or> (\<not> exists_here ?W x \<and> \<not> bearer))\<rparr>"
  have attrs:
    "((\<forall>x. exists_here ?W x \<longrightarrow> \<not> attr_divided ?A x) \<longleftrightarrow> unity) \<and>
     ((\<forall>x. exists_here ?W x \<longrightarrow> (\<exists>k. attr_representable ?A x k)) \<longleftrightarrow> knowledge) \<and>
     ((\<forall>x. exists_here ?W x \<longrightarrow> (\<exists>p. attr_fitting ?A x p)) \<longleftrightarrow> fitting) \<and>
     ((\<forall>x p. attr_fitting ?A x p \<longrightarrow> exists_here ?W x) \<longleftrightarrow> bearer)"
    using hp ha by auto
  show ?thesis
    apply (rule exI[of _ ?W], rule exI[of _ ?A], rule conjI[OF residual_basis])
    apply (rule conjI)
     apply (simp add: residual_world_def res_edge_def residual_all)
    apply (rule conjI)
     apply (simp add: residual_world_def res_edge_def res_end_def residual_all residual_ex; blast)
    apply (rule conjI)
     apply (simp add: residual_world_def res_support_def residual_ex)
    apply (rule conjI)
     apply (simp add: residual_world_def)
    apply (rule conjI)
     apply (simp add: residual_world_def residual_ex)
    by (rule attrs)
qed
end
