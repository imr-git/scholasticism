theory Integrated_Creation
  imports Integrated_Constitution Integrated_Change CausesXX CausesXVIII CausesXXI
begin

text \<open>The hylomorphic observation is made at zero. Prior matter is present
  before the fruit, its form, and its accidental qualifications appear.\<close>
definition origin_available :: "real \<Rightarrow> body_topic \<Rightarrow> bool" where
  "origin_available t x \<longleftrightarrow> ((x = Old_Topic Fruit \<or> x = Fruit_Form \<or> x = Warmth \<or> x = Warm_Fruit) \<longrightarrow> 0 \<le> t)"
definition present_role where
  "present_role t r a x \<longleftrightarrow> r a x \<and> origin_available t a \<and> origin_available t x"
text \<open>The portion of matter received in the fruit previously belonged to the parent tree.\<close>
definition origin_material where
  "origin_material t a x \<longleftrightarrow> present_role t (materially_supports natural_world) a x \<or>
    (t < 0 \<and> a = Integrated_Constitution.Fruit_Matter \<and> x = Old_Topic Tree)"
definition origin_produces where
  "origin_produces t a x \<longleftrightarrow> present_role t (produces natural_world) a x \<and>
    (a = Old_Topic Tree \<longrightarrow> x = Old_Topic Fruit \<longrightarrow> t = 0)"
definition origin_view where
  "origin_view t = natural_world\<lparr>w_actual := \<lambda>x. exists_here natural_world x \<and> origin_available t x,
   w_material := origin_material t,
   w_formal := present_role t (gives_form_to natural_world), w_efficient := origin_produces t,
   w_final := present_role t (is_end_for natural_world), w_inheres := present_role t (is_borne_by natural_world),
   w_depends := \<lambda>x a. (origin_material t a x \<or> present_role t (gives_form_to natural_world) a x) \<or>
      origin_produces t a x \<or> present_role t (is_end_for natural_world) a x\<rparr>"

theorem generation_is_constitution: "origin_view 0 = natural_world"
proof -
  have role: "present_role 0 r = r" for r by (intro ext; simp add: present_role_def origin_available_def)
  have material: "origin_material 0 = materially_supports natural_world" by (intro ext; simp add: origin_material_def role)
  have prod: "origin_produces 0 = produces natural_world" by (intro ext; simp add: origin_produces_def role)
  show ?thesis by (simp add: origin_view_def role material prod origin_available_def natural_world_def)
qed

theorem restricts_to_change:
  "(exists_here (origin_view t) (Old_Topic x) \<longleftrightarrow> exists_here (world_at_time t) x) \<and>
   (produces (origin_view t) (Old_Topic a) (Old_Topic x) \<longleftrightarrow> produces (world_at_time t) a x)"
proof -
  have not_producer: "\<not> produces sample_world Fruit x" by (simp add: sample_world_def)
  show ?thesis using not_producer
    by (auto simp: origin_view_def origin_produces_def present_role_def origin_available_def
        natural_world_def efficient_role_def world_at_time_def)
qed

text \<open>XXI.1, §§5–6, 13–15. Every creature actual at an instant receives
  present positive efficient influence from the first source at that instant.\<close>
theorem present_influx:
  "produces (origin_view t) (Old_Topic First) x \<longleftrightarrow> (exists_here (origin_view t) x \<and> x \<noteq> Old_Topic First)"
proof (cases x)
  case (Old_Topic part)
  then show ?thesis by (cases part; simp add: origin_view_def origin_produces_def present_role_def
    origin_available_def natural_world_def efficient_role_def sample_world_def)
qed (simp_all add: origin_view_def origin_produces_def present_role_def origin_available_def
    natural_world_def efficient_role_def)

text \<open>The modeled production presupposes a material cause already present
  before its terminus. Supplying the entire material order requires supply
  of such subjects. Absence of a subject concerns the particular production.\<close>
definition origin_presupposes where
  "origin_presupposes t x m \<longleftrightarrow> materially_supports (origin_view t) m x \<and> (\<forall>u<t. exists_here (origin_view u) m)"
definition origin_supplies where
  "origin_supplies t a x \<longleftrightarrow> produces (origin_view t) a x \<and>
    (\<forall>m. origin_presupposes t x m \<longrightarrow> produces (origin_view t) a m)"
definition without_subject where
  "without_subject t a x \<longleftrightarrow> origin_supplies t a x \<and> \<not> (\<exists>m. origin_presupposes t x m)"

abbreviation first_matter_item where "first_matter_item \<equiv> Integrated_Constitution.Fruit_Matter"

lemma no_prior_matter: "\<not> (\<exists>m. origin_presupposes t first_matter_item m)"
proof
  assume "\<exists>m. origin_presupposes t first_matter_item m"
  then obtain m where "materially_supports (origin_view t) m first_matter_item" unfolding origin_presupposes_def by blast
  then show False by (cases m; simp add: origin_view_def origin_material_def present_role_def natural_world_def material_role_def)
qed

lemma matter_present: "exists_here (origin_view t) first_matter_item"
  by (simp add: origin_view_def origin_available_def natural_world_def)

text \<open>The matter always belongs to an actual substantial whole. The specified
  portion belongs to the tree before zero and to the fruit thereafter.\<close>
theorem matter_in_successive_bodies:
  "\<exists>b. exists_here (origin_view t) b \<and> w_substance (origin_view t) b \<and> materially_supports (origin_view t) first_matter_item b \<and>
    (t < 0 \<longrightarrow> b = Old_Topic Tree) \<and> (0 \<le> t \<longrightarrow> b = Old_Topic Fruit)"
proof (cases "t < 0")
  case True
  then show ?thesis by (intro exI[of _ "Old_Topic Tree"]; simp add: origin_view_def
    origin_material_def origin_available_def natural_world_def sample_world_def)
next
  case False
  then show ?thesis by (intro exI[of _ "Old_Topic Fruit"]; simp add: origin_view_def
    origin_material_def present_role_def origin_available_def natural_world_def sample_world_def material_role_def)
qed

text \<open>XX.1, §§8–16 and XX.5, §§6–11. On the hypothesis of a beginningless
  history, first matter receives its being without a material subject. Every
  proposed first instant has an earlier instant at which matter already exists.\<close>
theorem matter_without_subject_or_first_instant:
  "(\<forall>t. without_subject t (Old_Topic First) first_matter_item \<and>
      depends_on (origin_view t) first_matter_item (Old_Topic First)) \<and>
   \<not> (\<exists>t. exists_here (origin_view t) first_matter_item \<and> (\<forall>u<t. \<not> exists_here (origin_view u) first_matter_item))"
proof
  show "\<forall>t. without_subject t (Old_Topic First) first_matter_item \<and>
      depends_on (origin_view t) first_matter_item (Old_Topic First)"
  proof
    fix t
    have eff: "produces (origin_view t) (Old_Topic First) first_matter_item"
      using present_influx[of t first_matter_item] matter_present[of t] by simp
    then have entire: "origin_supplies t (Old_Topic First) first_matter_item"
      using no_prior_matter unfolding origin_supplies_def by auto
    have origin: "without_subject t (Old_Topic First) first_matter_item \<and> w_producible (origin_view t) first_matter_item"
      by (rule dm_20_01_origin_of_participated_being[where
          receivesWholeBeingFrom="\<lambda>x a. origin_supplies t a x" and presupposesSubject="origin_presupposes t"
          and canBeCreatedBy="\<lambda>x _. w_producible (origin_view t) x" and createdBy="\<lambda>x a. without_subject t a x"])
         (use entire no_prior_matter[of t] in \<open>auto simp: without_subject_def origin_view_def natural_world_def\<close>)
    with eff show "without_subject t (Old_Topic First) first_matter_item \<and>
        depends_on (origin_view t) first_matter_item (Old_Topic First)" by (simp add: origin_view_def)
  qed
  show "\<not> (\<exists>t. exists_here (origin_view t) first_matter_item \<and> (\<forall>u<t. \<not> exists_here (origin_view u) first_matter_item))"
  proof
    assume "\<exists>t. exists_here (origin_view t) first_matter_item \<and> (\<forall>u<t. \<not> exists_here (origin_view u) first_matter_item)"
    then obtain t where first: "\<forall>u<t. \<not> exists_here (origin_view u) first_matter_item" by blast
    have "t - 1 < (t::real)" by simp
    with first matter_present[of "t - 1"] show False by blast
  qed
qed

text \<open>XIII.5, XV.5, XX.1, §§12–16. The matter in the natural union is the
  unique material subject that the generation of the fruit presupposes.\<close>
theorem prior_subject_of_fruit:
  "origin_presupposes 0 (Old_Topic Fruit) m \<longleftrightarrow> m = first_matter_item"
proof
  assume "origin_presupposes 0 (Old_Topic Fruit) m"
  then have mat: "materially_supports natural_world m (Old_Topic Fruit)"
    by (simp add: origin_presupposes_def generation_is_constitution)
  show "m = first_matter_item"
  proof (cases m)
    case (Old_Topic part)
    with mat show ?thesis by (cases part; simp add: natural_world_def material_role_def sample_world_def)
  qed (use mat in \<open>simp_all add: natural_world_def material_role_def\<close>)
next
  assume "m = first_matter_item"
  with fruit_constitution_and_warmth matter_present show "origin_presupposes 0 (Old_Topic Fruit) m"
    unfolding origin_presupposes_def generation_is_constitution by blast
qed

text \<open>XX.1 and XX.4, §§10–17. The first source supplies both the fruit and
  its prior matter. The generation of the fruit has a subject. The tree
  produces the fruit but does not also supply that matter.\<close>
theorem creation_and_generation:
  "without_subject 0 (Old_Topic First) first_matter_item \<and> origin_supplies 0 (Old_Topic First) (Old_Topic Fruit) \<and>
   produces (origin_view 0) (Old_Topic Tree) (Old_Topic Fruit) \<and>
   \<not> origin_supplies 0 (Old_Topic Tree) (Old_Topic Fruit) \<and> (\<forall>a. \<not> without_subject 0 a (Old_Topic Fruit))"
proof -
  have generated: "produces (origin_view 0) (Old_Topic Tree) (Old_Topic Fruit)"
    using fruit_constitution_and_warmth unfolding generation_is_constitution by blast
  have first: "produces (origin_view 0) (Old_Topic First) (Old_Topic Fruit)"
    by (simp add: generation_is_constitution natural_world_def efficient_role_def sample_world_def)
  have original: "without_subject 0 (Old_Topic First) first_matter_item"
    using matter_without_subject_or_first_instant by blast
  have no_tree: "\<not> produces (origin_view 0) (Old_Topic Tree) first_matter_item"
    by (simp add: generation_is_constitution natural_world_def efficient_role_def)
  from generated first original no_tree show ?thesis
    by (auto simp: without_subject_def origin_supplies_def prior_subject_of_fruit)
qed

text \<open>XXI.1–3. On every interval from generation onward the first source
  sustains the same fruit. Its matter remains a cause when the tree no longer
  acts on it. The permanent fruit has endured through that interval.\<close>
theorem conservation_after_generation:
  assumes later: "0 < t"
  shows "(\<forall>u. 0 \<le> u \<longrightarrow> u \<le> t \<longrightarrow> produces (origin_view u) (Old_Topic First) (Old_Topic Fruit)) \<and>
   exists_here (origin_view t) (Old_Topic Fruit) \<and> depends_on (origin_view t) (Old_Topic Fruit) first_matter_item \<and>
   depends_on (origin_view t) (Old_Topic Fruit) (Old_Topic First) \<and>
   \<not> depends_on (origin_view t) (Old_Topic Fruit) (Old_Topic Tree) \<and> perseveres Fruit t"
proof -
  have continuous: "produces (origin_view u) (Old_Topic First) (Old_Topic Fruit)" if "0 \<le> u" for u
    using restricts_to_change[of u Fruit First] that by (simp add: world_at_time_def sample_world_def)
  with later have actual: "exists_here (origin_view t) (Old_Topic Fruit)"
    using present_influx[of t "Old_Topic Fruit"] by auto
  have material: "materially_supports natural_world first_matter_item (Old_Topic Fruit)" using fruit_constitution_and_warmth by blast
  from continuous actual later material show ?thesis
    by (auto simp: origin_view_def origin_material_def origin_produces_def present_role_def origin_available_def natural_world_def
      material_role_def formal_role_def efficient_role_def final_role_def sample_world_def fruit_perseveres_iff)
qed

text \<open>XVIII.1, §§5–9, 14–17. The tree generates a substantial whole in
  prior matter. The first cause concurs in that same secondary production.\<close>
theorem concurrent_generation_in_matter:
  "let W = origin_view 0 in produces W (Old_Topic Tree) (Old_Topic Fruit) \<and>
   (\<exists>b. produces W (Old_Topic Tree) b \<and> produces W (Old_Topic First) b) \<and>
   \<not> without_subject 0 (Old_Topic Tree) (Old_Topic Fruit)"
proof -
  let ?W = "origin_view 0"
  let ?generated = "\<lambda>a b m. (\<exists>f. fruit_union m f b) \<and> produces ?W a b \<and> origin_presupposes 0 b m"
  let ?uses = "\<lambda>a m. \<exists>b. produces ?W a b \<and> origin_presupposes 0 b m"
  have prior: "origin_presupposes 0 (Old_Topic Fruit) first_matter_item" by (simp add: prior_subject_of_fruit)
  have form: "\<exists>f. fruit_union first_matter_item f (Old_Topic Fruit)" by (simp add: fruit_union_def)
  have edges: "produces ?W (Old_Topic Tree) (Old_Topic Fruit)" "produces ?W (Old_Topic First) (Old_Topic Fruit)"
    using creation_and_generation unfolding origin_supplies_def by blast+
  show ?thesis unfolding Let_def
    by (rule dm_18_01_secondary_efficiency[where introducesInto="?generated" and presupposes="?uses"
        and m=first_matter_item and dependsOnFirstInActing="\<lambda>a. \<exists>b. produces ?W a b \<and> produces ?W (Old_Topic First) b"])
       (use form prior edges in \<open>auto simp: without_subject_def\<close>)
qed

text \<open>XXI.3, §§4–10. A per se efficient conserver must supply the same
  fruit at each positive time. Testing the candidate at time one excludes
  the generator and each other finite producer.\<close>
theorem sole_continuing_producer:
  "let keeps = \<lambda>a b. \<forall>t>0. produces (origin_view t) a b in
   keeps (Old_Topic First) (Old_Topic Fruit) \<and> (\<forall>a. keeps a (Old_Topic Fruit) \<longrightarrow> a = Old_Topic First)"
proof -
  let ?keeps = "\<lambda>a b. \<forall>t>0. produces (origin_view t) a b"
  have only: "a = Old_Topic First" if kept: "?keeps a (Old_Topic Fruit)" for a
  proof -
    have at_one: "produces (origin_view 1) a (Old_Topic Fruit)" using kept[rule_format, of 1] by simp
    show ?thesis
    proof (cases a)
      case (Old_Topic agent)
      with at_one show ?thesis by (cases agent; simp add: origin_view_def origin_produces_def present_role_def
          efficient_role_def natural_world_def sample_world_def)
    qed (use at_one in \<open>simp_all add: origin_view_def origin_produces_def present_role_def efficient_role_def natural_world_def\<close>)
  qed
  have kept: "?keeps (Old_Topic First) (Old_Topic Fruit)"
  proof (intro allI impI)
    fix u :: real assume pos: "0 < u"
    have interval: "\<forall>v. 0 \<le> v \<longrightarrow> v \<le> u \<longrightarrow> produces (origin_view v) (Old_Topic First) (Old_Topic Fruit)"
      using conservation_after_generation[OF pos] by blast
    from interval[rule_format, of u] pos show "produces (origin_view u) (Old_Topic First) (Old_Topic Fruit)" by simp
  qed
  have substance: "w_substance natural_world (Old_Topic Fruit) \<and> Old_Topic Fruit \<noteq> Old_Topic First"
    by (simp add: natural_world_def sample_world_def)
  have univocal: "\<forall>a. a = Old_Topic Tree \<longrightarrow> \<not> ?keeps a (Old_Topic Fruit)"
    using only[of "Old_Topic Tree"] by auto
  have equivocal: "\<forall>a. (a \<noteq> Old_Topic First \<and> a \<noteq> Old_Topic Tree) \<longrightarrow> \<not> ?keeps a (Old_Topic Fruit)"
    using only by blast
  show ?thesis unfolding Let_def
    apply (rule dm_21_03_substantial_conservation[where createdSubstance="\<lambda>b. w_substance natural_world b \<and> b \<noteq> Old_Topic First"
        and perSeConservesSubstance="?keeps" and univocalSecondary="\<lambda>a _. a = Old_Topic Tree"
        and equivocalSecondary="\<lambda>a _. a \<noteq> Old_Topic First \<and> a \<noteq> Old_Topic Tree"])
    apply (rule substance)
    apply (intro impI; rule kept)
    apply blast
    apply (rule univocal)
    by (rule equivocal)
qed

end
