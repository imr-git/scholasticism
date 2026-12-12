theory World_Basis_Models
  imports World_Extension
begin

text \<open>The following index splits the scope and contribution biconditionals
  and the endpoint and inherence conjunctions of the world basis. Every
  formula is still interpreted on the original world record.\<close>

datatype world_law =
  Law_scope_possible | Law_possible_scope | Law_source_substance
  | Law_source_outside_categories | Law_feature | Law_aggregate
  | Law_actual_real | Law_producible_real | Law_intelligibility
  | Law_intentional | Law_source_actual | Law_source_unproducible
  | Law_ancestry | Law_producer_actual | Law_product_actual
  | Law_product_producible | Law_cause_dependence | Law_dependence_cause
  | Law_feature_actual | Law_bearer_actual | Law_feature_nonsubstance
  | Law_material_support

fun satisfies_world_law :: "'a suarez_world \<Rightarrow> world_law \<Rightarrow> bool" where
  "satisfies_world_law W Law_scope_possible = (\<forall>x. in_scope W x \<longrightarrow> can_exist W x)"
|   "satisfies_world_law W Law_possible_scope = (\<forall>x. can_exist W x \<longrightarrow> in_scope W x)"
|   "satisfies_world_law W Law_source_substance = (w_substance W (w_god W))"
|   "satisfies_world_law W Law_source_outside_categories = (\<not> w_categorized W (w_god W))"
|   "satisfies_world_law W Law_feature = (\<exists>x. in_scope W x \<and> \<not> w_substance W x)"
|   "satisfies_world_law W Law_aggregate = (\<exists>x. w_aggregate W x \<and> \<not> in_scope W x)"
|   "satisfies_world_law W Law_actual_real = (\<forall>x. exists_here W x \<longrightarrow> can_exist W x)"
|   "satisfies_world_law W Law_producible_real = (\<forall>x. w_producible W x \<longrightarrow> can_exist W x)"
|   "satisfies_world_law W Law_intelligibility = (\<forall>x. w_producible W x \<longrightarrow> conceived_as_possible W x)"
|   "satisfies_world_law W Law_intentional = (\<forall>x. is_thought_construct W x \<longrightarrow> \<not> can_exist W x)"
|   "satisfies_world_law W Law_source_actual = (exists_here W (w_god W))"
|   "satisfies_world_law W Law_source_unproducible = (\<not> w_producible W (w_god W))"
|   "satisfies_world_law W Law_ancestry = (common_ancestry W)"
|   "satisfies_world_law W Law_producer_actual = (\<forall>c x. produces W c x \<longrightarrow> exists_here W c)"
|   "satisfies_world_law W Law_product_actual = (\<forall>c x. produces W c x \<longrightarrow> exists_here W x)"
|   "satisfies_world_law W Law_product_producible = (\<forall>c x. produces W c x \<longrightarrow> w_producible W x)"
|   "satisfies_world_law W Law_cause_dependence = (\<forall>c x. proper_cause W c x \<longrightarrow> depends_on W x c)"
|   "satisfies_world_law W Law_dependence_cause = (\<forall>c x. depends_on W x c \<longrightarrow> proper_cause W c x)"
|   "satisfies_world_law W Law_feature_actual = (\<forall>f b. is_borne_by W f b \<longrightarrow> exists_here W f)"
|   "satisfies_world_law W Law_bearer_actual = (\<forall>f b. is_borne_by W f b \<longrightarrow> exists_here W b)"
|   "satisfies_world_law W Law_feature_nonsubstance = (\<forall>f b. is_borne_by W f b \<longrightarrow> \<not> w_substance W f)"
|   "satisfies_world_law W Law_material_support = (\<forall>f b. is_borne_by W f b \<longrightarrow> materially_supports W b f)"

lemma all_world_laws:
  "(\<forall>k. P k) \<longleftrightarrow>
   (P Law_scope_possible \<and> P Law_possible_scope \<and> P Law_source_substance \<and>
    P Law_source_outside_categories \<and> P Law_feature \<and> P Law_aggregate \<and>
    P Law_actual_real \<and> P Law_producible_real \<and> P Law_intelligibility \<and>
    P Law_intentional \<and> P Law_source_actual \<and> P Law_source_unproducible \<and>
    P Law_ancestry \<and> P Law_producer_actual \<and> P Law_product_actual \<and>
    P Law_product_producible \<and> P Law_cause_dependence \<and> P Law_dependence_cause \<and>
    P Law_feature_actual \<and> P Law_bearer_actual \<and> P Law_feature_nonsubstance \<and>
    P Law_material_support)"
  by (rule iffI; (intro conjI allI)?; (assumption | erule allE, assumption | case_tac k, simp_all)?)

lemma universal_iff_directions:
  "(\<forall>x. P x \<longleftrightarrow> Q x) \<longleftrightarrow> ((\<forall>x. P x \<longrightarrow> Q x) \<and> (\<forall>x. Q x \<longrightarrow> P x))"
  by blast

theorem world_basis_iff_elementary_laws:
  "world_basis W \<longleftrightarrow> (\<forall>k. satisfies_world_law W k)"
  unfolding world_basis_def adequate_def all_world_laws satisfies_world_law.simps
  by (simp only: universal_iff_directions all_conj_distrib imp_conjR conj_ac)

datatype basis_point = Point_G | Point_F | Point_H

lemma basis_point_all:
  "(\<forall>x::basis_point. P x) \<longleftrightarrow> P Point_G \<and> P Point_F \<and> P Point_H"
  by (metis basis_point.exhaust)

lemma basis_point_ex:
  "(\<exists>x::basis_point. P x) \<longleftrightarrow> P Point_G \<or> P Point_F \<or> P Point_H"
  by (metis basis_point.exhaust)

text \<open>The default world has one actual substance, one non-substantial
  possible entity and one out-of-scope aggregate. Each countermodel below
  specifies only the changes to this common interpretation.\<close>

definition default_basis_world :: "basis_point suarez_world" where
  "default_basis_world = \<lparr>
    w_actual = (\<lambda>x. x = Point_G),
    w_real = (\<lambda>x. x = Point_G \<or> x = Point_F),
    w_substance = (\<lambda>x. x = Point_G),
    w_immaterial = (\<lambda>_. False),
    w_categorized = (\<lambda>_. False),
    w_reason = (\<lambda>_. False),
    w_aggregate = (\<lambda>x. x = Point_H),
    w_direct = (\<lambda>x. x = Point_G \<or> x = Point_F),
    w_producible = (\<lambda>_. False),
    w_intelligible = (\<lambda>_. False),
    w_god = Point_G,
    w_material = (\<lambda>_ _. False),
    w_formal = (\<lambda>_ _. False),
    w_efficient = (\<lambda>_ _. False),
    w_final = (\<lambda>_ _. False),
    w_inheres = (\<lambda>_ _. False),
    w_depends = (\<lambda>_ _. False)\<rparr>"

fun world_law_countermodel :: "world_law \<Rightarrow> basis_point suarez_world" where
  "world_law_countermodel Law_scope_possible = default_basis_world\<lparr>
      w_real := (\<lambda>x. x = Point_G)\<rparr>"
|   "world_law_countermodel Law_possible_scope = default_basis_world\<lparr>
      w_real := (\<lambda>x. x = Point_G \<or> x = Point_F \<or> x = Point_H)\<rparr>"
|   "world_law_countermodel Law_source_substance = default_basis_world\<lparr>
      w_substance := (\<lambda>_. False)\<rparr>"
|   "world_law_countermodel Law_source_outside_categories = default_basis_world\<lparr>
      w_categorized := (\<lambda>x. x = Point_G)\<rparr>"
|   "world_law_countermodel Law_feature = default_basis_world\<lparr>
      w_substance := (\<lambda>x. x = Point_G \<or> x = Point_F)\<rparr>"
|   "world_law_countermodel Law_aggregate = default_basis_world\<lparr>
      w_aggregate := (\<lambda>_. False)\<rparr>"
|   "world_law_countermodel Law_actual_real = default_basis_world\<lparr>
      w_real := (\<lambda>x. x = Point_F),
      w_direct := (\<lambda>x. x = Point_F)\<rparr>"
|   "world_law_countermodel Law_producible_real = default_basis_world\<lparr>
      w_producible := (\<lambda>x. x = Point_H),
      w_intelligible := (\<lambda>x. x = Point_H)\<rparr>"
|   "world_law_countermodel Law_intelligibility = default_basis_world\<lparr>
      w_producible := (\<lambda>x. x = Point_F)\<rparr>"
|   "world_law_countermodel Law_intentional = default_basis_world\<lparr>
      w_reason := (\<lambda>x. x = Point_F)\<rparr>"
|   "world_law_countermodel Law_source_actual = default_basis_world\<lparr>
      w_actual := (\<lambda>_. False)\<rparr>"
|   "world_law_countermodel Law_source_unproducible = default_basis_world\<lparr>
      w_producible := (\<lambda>x. x = Point_G),
      w_intelligible := (\<lambda>x. x = Point_G)\<rparr>"
|   "world_law_countermodel Law_ancestry = default_basis_world\<lparr>
      w_actual := (\<lambda>x. x = Point_G \<or> x = Point_F)\<rparr>"
|   "world_law_countermodel Law_producer_actual = default_basis_world\<lparr>
      w_actual := (\<lambda>x. x = Point_G \<or> x = Point_F),
      w_producible := (\<lambda>x. x = Point_F),
      w_intelligible := (\<lambda>x. x = Point_F),
      w_efficient := (\<lambda>x y. (x = Point_G \<and> y = Point_F) \<or> (x = Point_H \<and> y = Point_F)),
      w_depends := (\<lambda>x y. (x = Point_F \<and> y = Point_G) \<or> (x = Point_F \<and> y = Point_H))\<rparr>"
|   "world_law_countermodel Law_product_actual = default_basis_world\<lparr>
      w_producible := (\<lambda>x. x = Point_F),
      w_intelligible := (\<lambda>x. x = Point_F),
      w_efficient := (\<lambda>x y. (x = Point_G \<and> y = Point_F)),
      w_depends := (\<lambda>x y. (x = Point_F \<and> y = Point_G))\<rparr>"
|   "world_law_countermodel Law_product_producible = default_basis_world\<lparr>
      w_actual := (\<lambda>x. x = Point_G \<or> x = Point_F),
      w_efficient := (\<lambda>x y. (x = Point_G \<and> y = Point_F)),
      w_depends := (\<lambda>x y. (x = Point_F \<and> y = Point_G))\<rparr>"
|   "world_law_countermodel Law_cause_dependence = default_basis_world\<lparr>
      w_formal := (\<lambda>x y. (x = Point_G \<and> y = Point_G))\<rparr>"
|   "world_law_countermodel Law_dependence_cause = default_basis_world\<lparr>
      w_depends := (\<lambda>x y. (x = Point_G \<and> y = Point_G))\<rparr>"
|   "world_law_countermodel Law_feature_actual = default_basis_world\<lparr>
      w_material := (\<lambda>x y. (x = Point_G \<and> y = Point_F)),
      w_inheres := (\<lambda>x y. (x = Point_F \<and> y = Point_G)),
      w_depends := (\<lambda>x y. (x = Point_F \<and> y = Point_G))\<rparr>"
|   "world_law_countermodel Law_bearer_actual = default_basis_world\<lparr>
      w_actual := (\<lambda>x. x = Point_G \<or> x = Point_F),
      w_producible := (\<lambda>x. x = Point_F),
      w_intelligible := (\<lambda>x. x = Point_F),
      w_material := (\<lambda>x y. (x = Point_H \<and> y = Point_F)),
      w_efficient := (\<lambda>x y. (x = Point_G \<and> y = Point_F)),
      w_inheres := (\<lambda>x y. (x = Point_F \<and> y = Point_H)),
      w_depends := (\<lambda>x y. (x = Point_F \<and> y = Point_G) \<or> (x = Point_F \<and> y = Point_H))\<rparr>"
|   "world_law_countermodel Law_feature_nonsubstance = default_basis_world\<lparr>
      w_material := (\<lambda>x y. (x = Point_G \<and> y = Point_G)),
      w_inheres := (\<lambda>x y. (x = Point_G \<and> y = Point_G)),
      w_depends := (\<lambda>x y. (x = Point_G \<and> y = Point_G))\<rparr>"
|   "world_law_countermodel Law_material_support = default_basis_world\<lparr>
      w_actual := (\<lambda>x. x = Point_G \<or> x = Point_F),
      w_producible := (\<lambda>x. x = Point_F),
      w_intelligible := (\<lambda>x. x = Point_F),
      w_efficient := (\<lambda>x y. (x = Point_G \<and> y = Point_F)),
      w_inheres := (\<lambda>x y. (x = Point_F \<and> y = Point_G)),
      w_depends := (\<lambda>x y. (x = Point_F \<and> y = Point_G))\<rparr>"
  
lemma countermodel_no_two_steps:
  "\<not> (produces (world_law_countermodel k) x y \<and> produces (world_law_countermodel k) y z)"
  by (cases k) (auto simp: default_basis_world_def)

lemma countermodel_paths:
  "production_path (world_law_countermodel k) a b \<longleftrightarrow>
   a = b \<or> produces (world_law_countermodel k) a b"
proof
  let ?R = "produces (world_law_countermodel k)"
  assume chain: "rtranclp ?R a b"
  from chain show "a = b \<or> ?R a b"
  proof (induction rule: rtranclp_induct)
    case base
    then show ?case by simp
  next
    case (step y z)
    then show ?case using countermodel_no_two_steps[of k a y z] by blast
  qed
next
  assume "a = b \<or> produces (world_law_countermodel k) a b"
  then show "production_path (world_law_countermodel k) a b" by (auto intro: r_into_rtranclp)
qed

theorem countermodel_satisfies_exactly_remaining_laws:
  "satisfies_world_law (world_law_countermodel omitted) tested \<longleftrightarrow> tested \<noteq> omitted"
  by (cases omitted; cases tested;
      simp only: satisfies_world_law.simps common_ancestry_def countermodel_paths;
      simp add: basis_point_all basis_point_ex proper_cause_def default_basis_world_def)

theorem elementary_world_law_independent:
  "\<exists>W :: basis_point suarez_world.
      (\<forall>k. k \<noteq> omitted \<longrightarrow> satisfies_world_law W k) \<and> \<not> satisfies_world_law W omitted"
  by (intro exI[of _ "world_law_countermodel omitted"])
     (simp add: countermodel_satisfies_exactly_remaining_laws)

corollary countermodel_fails_world_basis:
  "\<not> world_basis (world_law_countermodel omitted)"
  unfolding world_basis_iff_elementary_laws
  using countermodel_satisfies_exactly_remaining_laws[of omitted omitted] by blast

text \<open>The three points used above also give the sharp size bound for a full
  basis. On a larger domain all topics outside the three witnesses may be
  left outside the scope of the inquiry.\<close>

definition three_point_world :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a suarez_world" where
  "three_point_world g f h = \<lparr>
    w_actual = (\<lambda>x. x = g), w_real = (\<lambda>x. x = g \<or> x = f),
    w_substance = (\<lambda>x. x = g), w_immaterial = (\<lambda>_. False),
    w_categorized = (\<lambda>_. False), w_reason = (\<lambda>_. False),
    w_aggregate = (\<lambda>x. x = h), w_direct = (\<lambda>x. x = g \<or> x = f),
    w_producible = (\<lambda>_. False), w_intelligible = (\<lambda>_. False), w_god = g,
    w_material = (\<lambda>_ _. False), w_formal = (\<lambda>_ _. False),
    w_efficient = (\<lambda>_ _. False), w_final = (\<lambda>_ _. False),
    w_inheres = (\<lambda>_ _. False), w_depends = (\<lambda>_ _. False)\<rparr>"

lemma three_point_world_satisfies_basis:
  assumes "g \<noteq> f" "g \<noteq> h" "f \<noteq> h"
  shows "world_basis (three_point_world g f h)"
  using assms
  unfolding world_basis_def adequate_def common_ancestry_def proper_cause_def three_point_world_def
  by auto

theorem world_basis_exists_iff_three_points:
  "(\<exists>W :: 'a suarez_world. world_basis W) \<longleftrightarrow> (\<exists>g f h :: 'a. g \<noteq> f \<and> g \<noteq> h \<and> f \<noteq> h)"
proof
  assume "\<exists>W :: 'a suarez_world. world_basis W"
  then obtain W :: "'a suarez_world" where "world_basis W" by blast
  then interpret B: world_basis W .
  obtain f where f: "in_scope W f" "\<not> w_substance W f" using B.feature by blast
  obtain h where h: "\<not> in_scope W h" using B.aggregate by blast
  have g: "in_scope W (w_god W)" using B.scope B.actual_real[OF B.source_actual]
    unfolding adequate_def by blast
  show "\<exists>g f h :: 'a. g \<noteq> f \<and> g \<noteq> h \<and> f \<noteq> h"
    apply (rule exI[of _ "w_god W"], rule exI[of _ f], rule exI[of _ h])
    using g f h B.source_substance by auto
next
  assume "\<exists>g f h :: 'a. g \<noteq> f \<and> g \<noteq> h \<and> f \<noteq> h"
  then obtain g f h :: "'a" where distinct: "g \<noteq> f" "g \<noteq> h" "f \<noteq> h" by blast
  have "world_basis (three_point_world g f h)" by (rule three_point_world_satisfies_basis[OF distinct])
  then show "\<exists>W :: 'a suarez_world. world_basis W" by (rule exI)
qed

end
