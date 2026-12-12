theory Core_Consequences_Late
  imports Metaphysics
begin

lemma (in world_basis) actual_incidence:
  assumes "is_borne_by W f b"
  shows "in_scope W f \<and> \<not> w_substance W f \<and> exists_here W b \<and>
    materially_supports W b f \<and> depends_on W f b"
proof -
  have i: "exists_here W f \<and> exists_here W b \<and> \<not> w_substance W f \<and> materially_supports W b f"
    using inherence[OF assms] .
  have "proper_cause W b f" using i unfolding proper_cause_def by blast
  then show ?thesis using i contribution[of b f] actual_real[of f] scope unfolding adequate_def by blast
qed

datatype late_point = Source_P | Feature_P | Faculty_P | Body_P | Heap_P

definition admissible_incidence where
  "admissible_incidence r f b \<longleftrightarrow> (f = Feature_P \<or> f = Faculty_P) \<and> b \<noteq> Heap_P \<and> r f b"

definition late_edge where
  "late_edge c x \<longleftrightarrow> c = Source_P \<and> x \<noteq> Source_P \<and> x \<noteq> Heap_P"

definition incidence_world :: "(late_point \<Rightarrow> late_point \<Rightarrow> bool) \<Rightarrow> late_point suarez_world" where
  "incidence_world r = \<lparr>w_actual = (\<lambda>x. x \<noteq> Heap_P), w_real = (\<lambda>x. x \<noteq> Heap_P),
    w_substance = (\<lambda>x. x = Source_P \<or> x = Body_P), w_immaterial = (\<lambda>_. False),
    w_categorized = (\<lambda>_. False), w_reason = (\<lambda>_. False), w_aggregate = (\<lambda>x. x = Heap_P),
    w_direct = (\<lambda>x. x \<noteq> Heap_P), w_producible = (\<lambda>x. x \<noteq> Source_P \<and> x \<noteq> Heap_P),
    w_intelligible = (\<lambda>x. x \<noteq> Source_P \<and> x \<noteq> Heap_P), w_god = Source_P,
    w_material = (\<lambda>b f. admissible_incidence r f b), w_formal = (\<lambda>_ _. False),
    w_efficient = late_edge, w_final = (\<lambda>_ _. False), w_inheres = admissible_incidence r,
    w_depends = (\<lambda>f b. admissible_incidence r f b \<or> late_edge b f)\<rparr>"

lemma incidence_world_basis: "world_basis (incidence_world r)"
proof -
  have reach: "rtranclp late_edge Source_P x" if x: "x \<noteq> Heap_P" for x
    by (cases "x = Source_P") (use x in \<open>auto simp: late_edge_def intro: r_into_rtranclp\<close>)
  have common: "common_ancestry (incidence_world r)"
    unfolding common_ancestry_def incidence_world_def using reach by auto
  show ?thesis
    apply unfold_locales
    using common
    by (auto simp: incidence_world_def adequate_def proper_cause_def late_edge_def
        admissible_incidence_def intro!: exI[of _ Feature_P])
qed

theorem two_substantial_bearers:
  "\<exists>W :: late_point suarez_world. world_basis W \<and> (\<exists>f b c. b \<noteq> c \<and>
    w_substance W b \<and> w_substance W c \<and> is_borne_by W f b \<and> is_borne_by W f c)"
proof -
  let ?W = "incidence_world (\<lambda>f b. f = Feature_P \<and> (b = Source_P \<or> b = Body_P))"
  have "w_substance ?W Source_P \<and> w_substance ?W Body_P \<and>
      is_borne_by ?W Feature_P Source_P \<and> is_borne_by ?W Feature_P Body_P"
    by (simp add: incidence_world_def admissible_incidence_def)
  then show ?thesis using incidence_world_basis[of "\<lambda>f b. f = Feature_P \<and> (b = Source_P \<or> b = Body_P)"]
    by (meson late_point.distinct)
qed

theorem support_need_not_compose:
  "\<exists>W :: late_point suarez_world. world_basis W \<and> (\<exists>a f b.
    is_borne_by W a f \<and> is_borne_by W f b \<and> \<not> materially_supports W b a)"
proof -
  let ?r = "\<lambda>f b. (f = Feature_P \<and> b = Faculty_P) \<or> (f = Faculty_P \<and> b = Body_P)"
  have "is_borne_by (incidence_world ?r) Feature_P Faculty_P \<and>
      is_borne_by (incidence_world ?r) Faculty_P Body_P \<and>
      \<not> materially_supports (incidence_world ?r) Body_P Feature_P"
    by (simp add: incidence_world_def admissible_incidence_def)
  then show ?thesis using incidence_world_basis[of ?r] by blast
qed

theorem unoccupied_late_predicates:
  "\<exists>W :: late_point suarez_world. world_basis W \<and>
     (\<forall>f b. \<not> is_borne_by W f b) \<and> (\<forall>x. \<not> w_categorized W x) \<and>
     (\<forall>x. \<not> w_immaterial W x) \<and> (\<forall>x. \<not> is_thought_construct W x)"
  apply (rule exI[of _ "incidence_world (\<lambda>_ _. False)"])
  using incidence_world_basis[of "\<lambda>_ _. False"]
  by (simp add: incidence_world_def admissible_incidence_def)

lemma privation_implies_lack:
  assumes "\<And>s q. privation s q \<Longrightarrow> lack s q \<and> apt s q"
  shows "privation s q \<Longrightarrow> lack s q"
  using assms by blast

lemma degree_change_requires_ground_change:
  "degree a \<noteq> degree b \<Longrightarrow> a \<noteq> b" by auto

lemma successive_spatial_witness:
  assumes "before i j" "a \<noteq> b" "present s i a" "present s j b"
  shows "\<exists>t u p q. before t u \<and> p \<noteq> q \<and> present s t p \<and> present s u q"
  using assms by blast

lemma unequal_source_profiles:
  "from_source a s \<Longrightarrow> \<not> from_source b s \<Longrightarrow> a \<noteq> b" by auto

lemma (in world_basis) relation_tests_over_full_basis:
  "\<forall>s n. \<exists>R. ((\<forall>t. exists_here W t \<longrightarrow> R t) \<longleftrightarrow> s) \<and>
       ((\<forall>t. R t \<longrightarrow> exists_here W t) \<longleftrightarrow> n)"
proof (intro allI)
  fix s n :: bool
  obtain a where out: "\<not> in_scope W a" using aggregate by blast
  have absent: "\<not> exists_here W a" using out scope actual_real[of a] unfolding adequate_def by blast
  let ?R = "\<lambda>x. if exists_here W x then s else \<not> n"
  show "\<exists>R. ((\<forall>t. exists_here W t \<longrightarrow> R t) \<longleftrightarrow> s) \<and> ((\<forall>t. R t \<longrightarrow> exists_here W t) \<longleftrightarrow> n)"
    apply (rule exI[of _ ?R])
    using source_actual absent by auto
qed

lemma (in world_basis) color_and_quantity_comparison:
  assumes physical: "\<And>f b. is_borne_by W f b \<Longrightarrow> intrinsic f b"
      and c: "is_borne_by W color quantity" and q: "is_borne_by W quantity body"
  shows "intrinsic color quantity \<and> intrinsic quantity body \<and> in_scope W color \<and> in_scope W quantity"
  using physical[OF c] physical[OF q] actual_incidence[OF c] actual_incidence[OF q] by blast

lemma pure_length_change:
  "measure_dimension (Orchard_Line old) = 1 \<and> measure_dimension (Orchard_Line new) = 1 \<and>
   measure_species (Orchard_Line old) = measure_species (Orchard_Line new)" by simp

lemma external_description_no_intrinsic_change:
  fixes united mode difference :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "difference x b \<Longrightarrow> united x b \<or> mode x b" "\<not>united x b \<and> \<not>mode x b"
  shows "\<not>difference x b" using assms by blast

lemma outline_meets_quality_test:
  fixes disposition power sensible shape positive settled absolute nonquantitative :: "'a \<Rightarrow> bool"
  assumes classes: "\<And>q. disposition q \<or> power q \<or> sensible q \<or> shape q \<Longrightarrow>
       positive q \<and> settled q \<and> absolute q \<and> nonquantitative q" and "shape q"
  shows "positive q \<and> settled q \<and> absolute q \<and> nonquantitative q" using assms by blast

lemma therapeutic_further_end: "as_means therapy recovery \<Longrightarrow> \<exists>a e. as_means a e" by blast

lemma requirements_of_strict_contraries:
  fixes contrary positive_extremes full_exclusion :: "'a \<Rightarrow> bool"
  assumes "\<And>p. contrary p \<Longrightarrow> positive_extremes p" "\<And>p. contrary p \<Longrightarrow> full_exclusion p"
  shows "contrary p \<Longrightarrow> positive_extremes p \<and> full_exclusion p" using assms by blast

lemma first_instant_case:
  assumes "present x t \<and> (\<forall>u. before u t \<longrightarrow> \<not> present x u)"
  shows "\<exists>y t. present y t \<and> \<not> (\<exists>u. before u t \<and> present y u)" using assms by blast

lemma incorruptible_creature_witness:
  assumes "created s" "\<not> parts s" "destroyed s \<Longrightarrow> parts s"
  shows "\<exists>x. created x \<and> \<not>destroyed x" using assms by blast

lemma orchard_heat_increase:
  "inheres_at Paired (Heat Pomum) Pomum \<and> inheres_at Warmer (Heat Pomum) Pomum \<and>
   heat_intensity Paired Pomum < heat_intensity Warmer Pomum"
  by (simp add: inheres_at_def body_present_def world_at_time_def sample_world_def)

lemma whole_creation_and_subsistence:
  fixes complete subsists :: "'a \<Rightarrow> bool" and created_by :: "'b \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "created_by act_of_creation sky" "complete sky"
  shows "(\<exists>a x. created_by a x \<and> complete x) \<and>
     ((complete sky \<longrightarrow> subsists sky) \<longrightarrow> (\<exists>a x. created_by a x \<and> subsists x))"
  using assms by blast

end
