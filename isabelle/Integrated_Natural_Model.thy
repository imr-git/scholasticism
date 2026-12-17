theory Integrated_Natural_Model
  imports Integrated_Circumstances Integrated_Constitution
begin

abbreviation first_body where "first_body \<equiv> Old_Topic First"

lemma body_first_produces:
  "exists_here natural_world x \<Longrightarrow> x \<noteq> first_body \<Longrightarrow> produces natural_world first_body x"
  by (cases x; auto simp: natural_world_def efficient_role_def sample_world_def)

lemma body_first_unproduced: "world_unproduced natural_world first_body"
proof -
  have "\<not> produces natural_world x first_body" for x
    by (cases x; simp add: natural_world_def efficient_role_def sample_world_def)
  then show ?thesis unfolding world_unproduced_def by blast
qed

interpretation body_supply: immediate_supply natural_world
proof
  show "world_unproduced natural_world (w_god natural_world)" using body_first_unproduced
    by (simp add: natural_world_def)
next
  fix x e show "produces natural_world x e \<Longrightarrow> exists_here natural_world x"
    by (cases x; cases e; auto simp: natural_world_def efficient_role_def sample_world_def)
next
  fix x show "exists_here natural_world x \<Longrightarrow> x \<noteq> w_god natural_world \<Longrightarrow> produces natural_world (w_god natural_world) x"
    using body_first_produces[of x] by (simp add: natural_world_def)
qed

definition body_attributes :: "body_topic world_attributes" where
  "body_attributes = \<lparr>attr_divided = w_aggregate natural_world, attr_divisible = (\<lambda>x. x = Old_Topic Size),
    attr_representable = (\<lambda>x i. can_exist natural_world x \<and> i = first_body),
    attr_fitting = (\<lambda>x p. exists_here natural_world x \<and> (p = x \<or> is_borne_by natural_world p x)),
    attr_suited = (\<lambda>x y. exists_here natural_world x \<and> (x = y \<or> depends_on natural_world y x))\<rparr>"

lemma real_of_body_actual: "exists_here natural_world x \<Longrightarrow> can_exist natural_world x"
  by (cases x; auto simp: natural_world_def sample_world_def)

interpretation body_attr: attribute_laws natural_world body_attributes
proof
  fix x show "exists_here natural_world x \<Longrightarrow> \<not> attr_divided body_attributes x"
    by (cases x; auto simp: natural_world_def body_attributes_def sample_world_def)
next
  show "\<exists>x. exists_here natural_world x \<and> attr_divisible body_attributes x"
    by (intro exI[of _ "Old_Topic Size"]) (simp add: natural_world_def body_attributes_def sample_world_def)
qed (auto simp: body_attributes_def intro: real_of_body_actual)

interpretation body_scope: possible_essence "in_scope natural_world" "can_exist natural_world" "is_thought_construct natural_world"
    "w_aggregate natural_world" "w_substance natural_world" "w_immaterial natural_world" "w_categorized natural_world"
    "can_exist natural_world" "exists_here natural_world" "w_god natural_world"
  apply unfold_locales
  apply (simp_all add: natural_world_def sample_world_def)
  apply (intro exI[of _ "Old_Topic Size"], simp)
  apply (intro exI[of _ "Old_Topic Heap_Topic"], simp)
  subgoal for x by (cases x) auto
  done

definition body_apt where
  "body_apt f s \<longleftrightarrow> is_borne_by natural_world f s \<or> (f = Warmth \<and> s = Old_Topic Possible_Tree)"

text \<open>Here each efficiently produced term labels one exercised action. Several
  sources may cooperate in that action. The four roles are jointly inhabited.\<close>
interpretation natural_system: metaphysical_system natural_world body_attributes
    "proper_cause natural_world" "proper_cause natural_world"
    "\<lambda>k c. produces natural_world c k" id "\<lambda>k. \<exists>c. produces natural_world c k"
    "\<lambda>x. x \<noteq> Old_Topic Heap_Topic" body_apt
proof
  fix c x show "produces natural_world c x \<longleftrightarrow>
      (\<exists>k. (\<exists>d. produces natural_world d k) \<and> produces natural_world c k \<and> id k = x)" by auto
next
  show "common_ancestry natural_world" by (rule body_supply.common)
next
  show "\<exists>p. adequate (in_scope natural_world) (body_scope.covers p)"
    by (intro exI[of _ Real_Being]) (simp add: adequate_def subject_matter.covers.simps natural_world_def sample_world_def)
next
  fix x show "w_producible natural_world x \<Longrightarrow> can_exist natural_world x"
    by (cases x; auto simp: natural_world_def sample_world_def)
next
  fix x show "w_producible natural_world x \<Longrightarrow> conceived_as_possible natural_world x"
    by (simp add: natural_world_def sample_world_def)
next
  show "exists_here natural_world (w_god natural_world)" "\<not> w_producible natural_world (w_god natural_world)"
    by (simp_all add: natural_world_def sample_world_def)
next
  fix c x show "produces natural_world c x \<Longrightarrow> exists_here natural_world x \<and> w_producible natural_world x"
    by (cases c; cases x; auto simp: natural_world_def efficient_role_def sample_world_def)
next
  fix x show "is_thought_construct natural_world x \<longleftrightarrow> x \<noteq> Old_Topic Heap_Topic \<and> \<not> can_exist natural_world x"
    by (cases x; auto simp: natural_world_def sample_world_def)
next
  fix f s show "is_borne_by natural_world f s \<Longrightarrow>
    exists_here natural_world f \<and> exists_here natural_world s \<and> \<not> w_substance natural_world f \<and> body_apt f s"
    by (cases f; cases s; auto simp: body_apt_def natural_world_def sample_world_def)
next
  fix f s show "is_borne_by natural_world f s \<Longrightarrow> materially_supports natural_world s f" by (rule natural_constitution.natural_support)
next
  fix c x show "produces natural_world c x \<Longrightarrow> exists_here natural_world c" by (rule body_supply.order.actual_producer)
qed

theorem four_causes_in_one_order:
  "in_scope natural_world (Old_Topic Fruit) \<and> production_path natural_world (w_god natural_world) (Old_Topic Fruit) \<and>
   depends_on natural_world (Old_Topic Fruit) Fruit_Matter \<and> depends_on natural_world (Old_Topic Fruit) Fruit_Form \<and>
   depends_on natural_world (Old_Topic Fruit) (Old_Topic Tree) \<and> depends_on natural_world (Old_Topic Fruit) Propagation \<and>
   depends_on natural_world Warmth (Old_Topic Fruit) \<and> \<not> natural_constitution.essential_part Warmth (Old_Topic Fruit)"
proof -
  have actual: "exists_here natural_world (Old_Topic Fruit)"
    and direct: "in_scope natural_world (Old_Topic Fruit)" by (simp_all add: natural_world_def sample_world_def)
  have path: "production_path natural_world (w_god natural_world) (Old_Topic Fruit)"
    using natural_system.source_identification actual by blast
  have inherent: "is_borne_by natural_world Warmth (Old_Topic Fruit)" by (simp add: natural_world_def)
  from direct path fruit_constitution_and_warmth natural_system.origin_of_inhering_accident[OF inherent]
    natural_communication.proper_cause_iff_received_dependence
    show ?thesis unfolding proper_cause_def by blast
qed

text \<open>The fruit has two producers and bears this warmth. The endpoint
  of the mixed explanatory chain depends directly on one of the producers.\<close>
theorem two_producers_of_the_same_bearer:
  "produces natural_world (Old_Topic Tree) (Old_Topic Fruit) \<and>
   produces natural_world (Old_Topic First) (Old_Topic Fruit) \<and>
   is_borne_by natural_world Warmth (Old_Topic Fruit) \<and>
   materially_supports natural_world (Old_Topic Fruit) Warmth \<and>
   \<not> depends_on natural_world Warmth (Old_Topic Tree) \<and>
   produces natural_world (Old_Topic First) Warmth"
  by (simp add: natural_world_def material_role_def formal_role_def efficient_role_def final_role_def sample_world_def)

theorem dependence_fails_transitivity:
  "\<not> (\<forall>x y z. depends_on natural_world x y \<longrightarrow>
    depends_on natural_world y z \<longrightarrow> depends_on natural_world x z)"
  using two_producers_of_the_same_bearer four_causes_in_one_order by blast

end
