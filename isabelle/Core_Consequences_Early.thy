theory Core_Consequences_Early
  imports Metaphysics
begin

context world_basis
begin

text \<open>The catalogue follows here from the extensional scope law of the reduct.
  The original elimination proof in I.1 still requires its catalogue premise.\<close>
lemma early_scope_tests:
  "(\<exists>p. adequate (in_scope W) (base_scope.covers p)) \<and>
   (can_exist W (w_god W) \<and> in_scope W (w_god W) \<and> w_substance W (w_god W) \<and>
      \<not> w_categorized W (w_god W)) \<and>
   (\<exists>x. in_scope W x \<and> \<not> w_substance W x) \<and> (\<exists>x. w_aggregate W x \<and> \<not> in_scope W x)"
proof -
  have catalogue: "\<exists>p. adequate (in_scope W) (base_scope.covers p)"
    by (intro exI[of _ Real_Being]) (use scope in \<open>simp add: adequate_def\<close>)
  show ?thesis using catalogue scope actual_real[OF source_actual] source_substance
    source_outside_categories feature aggregate unfolding adequate_def by blast
qed

lemma early_excluded_aggregate: "\<exists>x. w_aggregate W x \<and> \<not> can_exist W x \<and> \<not> exists_here W x"
  using aggregate scope actual_real unfolding adequate_def by blast

lemma early_positive_addition:
  assumes absent: "\<And>x. positive x \<Longrightarrow> \<not> exists_here W x \<Longrightarrow> can_exist W x"
    and proposed: "positive x"
  shows "in_scope W x"
  using absent[OF proposed] actual_real[of x] scope unfolding adequate_def by blast

lemma early_material_knowable:
  assumes intellect: "\<And>x. can_exist W x \<Longrightarrow> \<exists>i. accuratelyRepresents x i"
    and actual: "exists_here W m"
  shows "\<exists>i. accuratelyRepresents m i"
  by (rule intellect[OF actual_real[OF actual]])

lemma early_role_division:
  "(proper_cause W c x \<longleftrightarrow> depends_on W x c) \<and>
   (proper_cause W c x \<longleftrightarrow> (materially_supports W c x \<or> gives_form_to W c x) \<or>
      (produces W c x \<or> is_end_for W c x))"
  using contribution[of c x] unfolding proper_cause_def by blast

lemma early_bearer_actual:
  assumes "is_borne_by W f b"
  shows "exists_here W f \<and> exists_here W b \<and> \<not> w_substance W f \<and> materially_supports W b f"
  by (rule inherence[OF assms])

lemma early_mediated_support:
  assumes "is_borne_by W f q" "is_borne_by W q b"
  shows "(\<exists>m. materially_supports W b m \<and> materially_supports W m f) \<and>
     depends_on W q b \<and> depends_on W f q"
  using inherence[OF assms(1)] inherence[OF assms(2)] contribution[of b q] contribution[of q f]
  unfolding proper_cause_def by blast

end

lemma early_kind_witness:
  assumes "p \<noteq> q" "species p = species q"
  shows "\<exists>x y. x \<noteq> y \<and> (\<exists>k. species x = k \<and> species y = k)"
  using assms by blast

lemma early_shared_abstraction:
  assumes shared: "species x = species y" and abstracts: "canAttendWithoutToken x (species x)"
  shows "\<exists>k. canAttendWithoutToken x k \<and> species x = k \<and> species y = k"
  by (rule exI[of _ "species x"]) (use shared abstracts in auto)

lemma early_generation_reuse:
  fixes liesIn arisesIn constituent supports :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes example_case: "\<exists>m g f whole. liesIn g m \<and> arisesIn f m \<and> constituent m whole"
  shows "(\<exists>m g. liesIn g m) \<and>
    ((\<forall>m x. liesIn x m \<or> arisesIn x m \<or> constituent m x \<longrightarrow> supports m x) \<longrightarrow>
      (\<exists>m g. liesIn g m \<and> supports m g))"
proof -
  obtain m g f whole where given: "liesIn g m" "arisesIn f m" "constituent m whole"
    using example_case by blast
  have additional: "\<exists>m g. liesIn g m \<and> supports m g"
    if support: "\<forall>m x. liesIn x m \<or> arisesIn x m \<or> constituent m x \<longrightarrow> supports m x"
  proof -
    have rule: "\<forall>x. liesIn x m \<or> arisesIn x m \<or> constituent m x \<longrightarrow> supports m x"
      using support by blast
    from dm_13_07_effects_of_matter[where inheresIn=liesIn and producedFromSubject=arisesIn
      and isMaterialConstituentOf=constituent and materiallyCauses=supports and m=m and g=g
      and f=f and whole=whole, OF given rule] given(1) show ?thesis by blast
  qed
  show ?thesis
  proof (intro conjI)
    show "\<exists>m g. liesIn g m" using given(1) by blast
    show "(\<forall>m x. liesIn x m \<or> arisesIn x m \<or> constituent m x \<longrightarrow> supports m x) \<longrightarrow> (\<exists>m g. liesIn g m \<and> supports m g)"
      by (rule impI, rule additional, assumption)
  qed
qed

lemma early_design_assertion:
  assumes affirmative: "\<And>p. correct (affirmation p) \<longleftrightarrow> states p"
    and negative: "\<And>p. correct (denial p) \<longleftrightarrow> \<not> states p"
  shows "(correct (affirmation p) \<longleftrightarrow> states p) \<and>
    (correct (denial p) \<longleftrightarrow> \<not> states p) \<and>
    (correct (affirmation p) \<or> correct (denial p)) \<and>
    \<not> (correct (affirmation p) \<and> correct (denial p))"
  using truth_of_composition_and_division[where affirms="affirmation p" and denies="denial p"
      and trueJudgment=correct and stateObtains=states and content=p, OF affirmative negative]
    affirmative[of p] negative[of p] by blast

lemma (in attribute_laws) early_attribute_instances:
  assumes witness: "\<exists>x. exists_here W x \<and> w_substance W x \<and> w_immaterial W x"
  shows "(\<exists>x. one_in_act W A x \<and> w_immaterial W x) \<and>
    (\<forall>x. exists_here W x \<longrightarrow> (\<exists>i. attr_representable A x i) \<and> (\<exists>p. attr_fitting A x p))"
  using witness undivided knowable perfection unfolding one_in_act_def by blast

datatype early_topic = Early_Source | Early_Quantity | Early_Color | Early_Aggregate

abbreviation early_material where
  "early_material c x \<equiv> (c = Early_Source \<and> x = Early_Quantity) \<or> (c = Early_Quantity \<and> x = Early_Color)"
abbreviation early_formal where "early_formal c x \<equiv> c = Early_Source \<and> x = Early_Source"
abbreviation early_efficient where
  "early_efficient c x \<equiv> c = Early_Source \<and> x \<noteq> Early_Source \<and> x \<noteq> Early_Aggregate"

definition early_world :: "early_topic suarez_world" where
  "early_world = \<lparr>w_actual = (\<lambda>x. x \<noteq> Early_Aggregate), w_real = (\<lambda>x. x \<noteq> Early_Aggregate),
    w_substance = (\<lambda>x. x = Early_Source), w_immaterial = (\<lambda>_. False), w_categorized = (\<lambda>_. False),
    w_reason = (\<lambda>_. False), w_aggregate = (\<lambda>x. x = Early_Aggregate), w_direct = (\<lambda>x. x \<noteq> Early_Aggregate),
    w_producible = (\<lambda>x. x \<noteq> Early_Source \<and> x \<noteq> Early_Aggregate),
    w_intelligible = (\<lambda>x. x \<noteq> Early_Source \<and> x \<noteq> Early_Aggregate), w_god = Early_Source,
    w_material = early_material, w_formal = early_formal, w_efficient = early_efficient, w_final = (\<lambda>_ _. False),
    w_inheres = (\<lambda>f b. early_material b f),
    w_depends = (\<lambda>x c. (early_material c x \<or> early_formal c x) \<or> early_efficient c x)\<rparr>"

lemma early_world_basis: "world_basis early_world"
proof -
  have reach: "exists_here early_world x \<Longrightarrow> production_path early_world Early_Source x" for x
  proof (cases "x = Early_Source")
    case True then show ?thesis by simp
  next
    case False
    assume "exists_here early_world x"
    with False have "produces early_world Early_Source x" by (simp add: early_world_def)
    then show ?thesis by (rule r_into_rtranclp)
  qed
  have common: "common_ancestry early_world" using reach unfolding common_ancestry_def by blast
  show ?thesis
    apply unfold_locales
    subgoal by (simp add: early_world_def adequate_def)
    subgoal by (simp add: early_world_def)
    subgoal by (simp add: early_world_def)
    subgoal by (intro exI[of _ Early_Quantity]) (simp add: early_world_def)
    subgoal by (intro exI[of _ Early_Aggregate]) (simp add: early_world_def)
    subgoal by (simp add: early_world_def)
    subgoal by (simp add: early_world_def)
    subgoal by (simp add: early_world_def)
    subgoal by (simp add: early_world_def)
    subgoal by (simp add: early_world_def)
    subgoal by (simp add: early_world_def)
    subgoal by (rule common)
    subgoal by (auto simp: early_world_def)
    subgoal by (simp add: early_world_def proper_cause_def)
    subgoal by (auto simp: early_world_def)
    done
qed

lemma early_immaterial_is_extra:
  "\<exists>W :: early_topic suarez_world. world_basis W \<and> \<not> (\<exists>x. exists_here W x \<and> w_immaterial W x)"
  apply (rule exI[of _ early_world], rule conjI)
  apply (rule early_world_basis)
  by (simp add: early_world_def)

lemma early_quantity_is_extra:
  "\<exists>W :: early_topic suarez_world. \<exists>quantity :: early_topic \<Rightarrow> bool.
    world_basis W \<and> \<not> (\<exists>x. quantity x \<and> in_scope W x \<and> \<not> w_substance W x)"
  by (intro exI[of _ early_world] exI[of _ "\<lambda>_. False"]) (simp add: early_world_basis)

lemma early_causal_limits:
  "\<exists>W :: early_topic suarez_world. world_basis W \<and> proper_cause W Early_Source Early_Source \<and>
     depends_on W Early_Source Early_Source \<and> is_borne_by W Early_Color Early_Quantity \<and>
     is_borne_by W Early_Quantity Early_Source \<and> \<not> w_substance W Early_Quantity \<and>
     \<not> materially_supports W Early_Source Early_Color"
  apply (rule exI[of _ early_world], rule conjI)
  apply (rule early_world_basis)
  by (simp add: proper_cause_def early_world_def)

end
