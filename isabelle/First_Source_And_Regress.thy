theory First_Source_And_Regress
  imports Integrated_Circumstances
begin

text \<open>DM XXIX.1 §§29–31. The indices of the intermediate causes specify
  their positions in a causal order at a single circumstance.\<close>
datatype regress_item = Source | Link nat | Magnitude | Possible | Lack | Mere_Heap

abbreviation viable where "viable x \<equiv> x \<noteq> Lack \<and> x \<noteq> Mere_Heap"
abbreviation present_item where "present_item x \<equiv> viable x \<and> x \<noteq> Possible"

fun regress_produces where
  "regress_produces Source x = (present_item x \<and> x \<noteq> Source)"
| "regress_produces (Link m) (Link n) = (n < m)"
| "regress_produces (Link _) Magnitude = True"
| "regress_produces _ _ = False"

abbreviation bears_size where
  "bears_size feature bearer \<equiv> feature = Magnitude \<and> bearer = Link 0"

definition regress_world :: "regress_item suarez_world" where
  "regress_world = \<lparr>
    w_actual = present_item, w_real = viable,
    w_substance = (\<lambda>x. viable x \<and> x \<noteq> Magnitude), w_immaterial = (\<lambda>x. x = Source),
    w_categorized = (\<lambda>x. viable x \<and> x \<noteq> Source), w_reason = (\<lambda>x. x = Lack),
    w_aggregate = (\<lambda>x. x = Mere_Heap), w_direct = viable,
    w_producible = (\<lambda>x. viable x \<and> x \<noteq> Source), w_intelligible = (\<lambda>x. viable x \<and> x \<noteq> Source),
    w_god = Source, w_material = (\<lambda>c x. bears_size x c), w_formal = (\<lambda>_ _. False),
    w_efficient = regress_produces, w_final = (\<lambda>_ _. False), w_inheres = bears_size,
    w_depends = (\<lambda>x c. bears_size x c \<or> regress_produces c x)\<rparr>"

definition regress_attributes :: "regress_item world_attributes" where
  "regress_attributes = \<lparr>attr_divided = (\<lambda>_. False), attr_divisible = (\<lambda>x. x = Magnitude),
     attr_representable = (\<lambda>x i. viable x \<and> i = Source),
     attr_fitting = (\<lambda>x p. present_item x \<and> p = x),
     attr_suited = (\<lambda>x y. present_item x \<and> y = x)\<rparr>"

lemma regress_endpoints:
  "regress_produces c x \<Longrightarrow> present_item c \<and> present_item x \<and> x \<noteq> Source"
  by (cases c; cases x) auto

interpretation regress_supply: immediate_supply regress_world
  by unfold_locales (auto simp: regress_world_def world_unproduced_def dest: regress_endpoints)

interpretation regress_scope: possible_essence
  "in_scope regress_world" "can_exist regress_world" "is_thought_construct regress_world"
  "w_aggregate regress_world" "w_substance regress_world" "w_immaterial regress_world"
  "w_categorized regress_world" "can_exist regress_world" "exists_here regress_world" Source
  by unfold_locales (auto simp: regress_world_def intro!: exI[of _ Magnitude])

interpretation regress_comm: world_communication regress_world "proper_cause regress_world"
  "\<lambda>c x. depends_on regress_world x c"
  by unfold_locales (auto simp: proper_cause_def regress_world_def)

interpretation regress_attr: attribute_laws regress_world regress_attributes
  by unfold_locales (auto simp: regress_attributes_def regress_world_def)

text \<open>Each product indexes one act in which its producers participate.\<close>
interpretation regress_model: metaphysical_system regress_world regress_attributes
  "proper_cause regress_world" "\<lambda>c x. depends_on regress_world x c"
  "\<lambda>k c. regress_produces c k" id "\<lambda>k. \<exists>c. regress_produces c k"
  "\<lambda>x. x = Lack" bears_size
  apply unfold_locales
  using regress_scope.god_direct regress_scope.god_substance regress_scope.god_outside_categories
    regress_scope.real_accident regress_scope.aggregate_witness
    regress_supply.common
  by (auto simp: regress_world_def adequate_def subject_matter.covers.simps
      intro!: exI[of _ Real_Being] dest: regress_endpoints)

theorem links_are_intermediate:
  "produces regress_world Source (Link n) \<and> produces regress_world (Link (Suc n)) (Link n) \<and>
   produces regress_world (Link n) Magnitude"
  by (simp add: regress_world_def)

theorem production_is_strict:
  "(\<forall>x. \<not> produces regress_world x x) \<and>
   (\<forall>a b c. produces regress_world a b \<longrightarrow> produces regress_world b c \<longrightarrow> produces regress_world a c)"
proof -
  have irrefl: "\<not> regress_produces x x" for x by (cases x) simp_all
  have trans: "regress_produces a b \<Longrightarrow> regress_produces b c \<Longrightarrow> regress_produces a c" for a b c
    by (cases a; cases b; cases c; auto)
  from irrefl trans show ?thesis by (auto simp: regress_world_def)
qed

theorem rooted_but_not_well_founded:
  "(\<exists>!g. exists_here regress_world g \<and> world_unproduced regress_world g) \<and>
   (\<forall>x. exists_here regress_world x \<longrightarrow> production_path regress_world Source x) \<and>
   \<not> wfP (produces regress_world)"
proof -
  have first: "exists_here regress_world Source" "world_unproduced regress_world Source"
    using regress_supply.first by (simp_all add: regress_world_def)
  have source: "(\<forall>x. exists_here regress_world x \<longrightarrow> production_path regress_world Source x) \<and>
    (\<forall>x. exists_here regress_world x \<longrightarrow> (world_unproduced regress_world x \<longleftrightarrow> x = Source))"
    using regress_model.source_identification by (simp add: regress_world_def)
  have infinite: "\<not> wfP (produces regress_world)"
  proof
    assume wf: "wfP (produces regress_world)"
    have "Link 0 \<in> range Link" by blast
    from wf[unfolded wfP_eq_minimal] this obtain z where
      "z \<in> range Link" and minimal: "\<forall>y. produces regress_world y z \<longrightarrow> y \<notin> range Link" by blast
    then obtain n where "z = Link n" by blast
    with minimal links_are_intermediate[of n] show False by blast
  qed
  from source first infinite show ?thesis by blast
qed

fun sample_rank :: "world_topic \<Rightarrow> nat" where
  "sample_rank First = 0" | "sample_rank Tree = 1" | "sample_rank _ = 2"

theorem sample_production_well_founded: "wfP (produces sample_world)"
  by (rule wfP_if_convertible_to_nat[where f=sample_rank]) (auto simp: sample_world_def)

end
