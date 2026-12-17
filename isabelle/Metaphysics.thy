theory Metaphysics
  imports
    DM_I_1 DM_II_4 Scope_Example Foundations01 Foundations02 Foundations03 Foundations04 Foundations05
    Foundations06 Foundations07 Foundations08 Foundations09 Foundations10 Foundations11 CausesXII
    CausesXIII CausesXIV CausesXV CausesXVI CausesXVII CausesXVIII CausesXIX CausesXX CausesXXI
    CausesXXII CausesXXIII CausesXXIV CausesXXV CausesXXVI CausesXXVII Substances28 Substances29
    Substances30 Substances31 Substances32 Substances33 Substances34 Substances35 Substances36
    Substances37 Substances38 Substances39 AccidentsXL AccidentsXLI AccidentsXLII AccidentsXLIII
    AccidentsXLIV AccidentsXLV AccidentsXLVI AccidentsXLVII AccidentsXLVIII AccidentsXLIX AccidentsL
    AccidentsLI AccidentsLII AccidentsLIII AccidentsLIV Constitution Possible_Essence
    Integrated_Circumstances Integrated_Predication Integrated_Natural_Model Integrated_Agency
    Section_Refinements World_Extension World_Basis_Models Integrated_Categories Integrated_Creation Integrated_Intellect Integrated_Substance_Order First_Source_And_Regress
begin

datatype origin_kind = First_Being | Produced_Being | Potential_Being

fun has_origin where
  "has_origin W x First_Being \<longleftrightarrow> x = w_god W"
| "has_origin W x Produced_Being \<longleftrightarrow> (\<exists>c. produces W c x)"
| "has_origin W x Potential_Being \<longleftrightarrow> merely_possible W x"

lemma unique_origin_cases:
  "(\<exists>!k. P k) \<longleftrightarrow>
   (P First_Being \<and> \<not> P Produced_Being \<and> \<not> P Potential_Being) \<or>
   (P Produced_Being \<and> \<not> P First_Being \<and> \<not> P Potential_Being) \<or>
   (P Potential_Being \<and> \<not> P First_Being \<and> \<not> P Produced_Being)"
proof -
  have cases: "k = First_Being \<or> k = Produced_Being \<or> k = Potential_Being" for k
    by (cases k) auto
  show ?thesis using cases origin_kind.distinct by metis
qed

theorem named_origin_partition_iff:
  assumes scope: "adequate (in_scope W) (can_exist W)"
      and actual_real: "\<And>x. exists_here W x \<Longrightarrow> can_exist W x"
      and target: "\<And>c x. produces W c x \<Longrightarrow> exists_here W x"
  shows "(\<forall>x. in_scope W x \<longleftrightarrow> (\<exists>!k. has_origin W x k)) \<longleftrightarrow>
    exists_here W (w_god W) \<and> (\<not> (\<exists>c. produces W c (w_god W))) \<and>
    (\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> (\<exists>c. produces W c x))"
proof -
  have scope': "in_scope W x \<longleftrightarrow> can_exist W x" for x using scope unfolding adequate_def by auto
  let ?P = "\<lambda>x. \<exists>c. produces W c x"
  have endpoint: "?P x \<Longrightarrow> exists_here W x" for x using target by auto
  show ?thesis
  proof
    assume partition: "\<forall>x. in_scope W x \<longleftrightarrow> (\<exists>!k. has_origin W x k)"
    have at: "in_scope W x \<longleftrightarrow> (\<exists>!k. has_origin W x k)" for x using partition by blast
    have one: "can_exist W (w_god W) \<longleftrightarrow>
       \<not> ?P (w_god W) \<and> \<not> (can_exist W (w_god W) \<and> \<not> exists_here W (w_god W))"
      using at[of "w_god W"] by (simp add: scope' unique_origin_cases world_potential_def)
    have actual: "exists_here W (w_god W)" using one endpoint[of "w_god W"] by blast
    have root: "\<not> ?P (w_god W)" using one actual actual_real[OF actual] by blast
    have others: "?P x" if "exists_here W x" "x \<noteq> w_god W" for x
      using at[of x] actual_real[OF that(1)] that by (simp add: scope' unique_origin_cases world_potential_def)
    show "exists_here W (w_god W) \<and> (\<not> ?P (w_god W)) \<and>
        (\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> ?P x)" using actual root others by blast
  next
    assume laws: "exists_here W (w_god W) \<and> (\<not> ?P (w_god W)) \<and>
        (\<forall>x. exists_here W x \<longrightarrow> x \<noteq> w_god W \<longrightarrow> ?P x)"
    show "\<forall>x. in_scope W x \<longleftrightarrow> (\<exists>!k. has_origin W x k)"
    proof
      fix x
      show "in_scope W x \<longleftrightarrow> (\<exists>!k. has_origin W x k)"
        using laws actual_real[of x] endpoint[of x]
        by (cases "x = w_god W"; cases "exists_here W x";
            auto simp: scope' unique_origin_cases world_potential_def)
    qed
  qed
qed

context metaphysical_system
begin

theorem direct_iff_unique_origin:
  "in_scope W x \<longleftrightarrow> (\<exists>!k. has_origin W x k)"
  using named_origin_partition_iff[OF scope.real_being_adequate[OF catalogue] scope.actual_has_essence]
    first_actual first_unproducible production being.actual_creature_has_cause by blast

theorem common_object_across_origins:
  assumes cases_agree: "\<And>k x. has_origin W x k \<Longrightarrow> agrees_in x being_aspect"
      and abstracts: "\<forall>b. (\<forall>x. can_exist W x \<longrightarrow> agrees_in x b) \<longrightarrow> (\<forall>x. can_exist W x \<longrightarrow> falls_under x b)"
  shows "\<exists>b. \<forall>x. in_scope W x \<longrightarrow> falls_under x b"
proof -
  have scope: "\<And>x. in_scope W x \<longleftrightarrow> can_exist W x"
    using scope.real_being_adequate[OF catalogue] unfolding adequate_def by blast
  have common: "\<forall>x. can_exist W x \<longrightarrow> agrees_in x being_aspect"
    using scope direct_iff_unique_origin cases_agree by blast
  from unity_of_objective_concept[OF common abstracts] scope show ?thesis by blast
qed

end

interpretation second_tree: model_situation With_Second .

theorem possible_tree_across_realizations:
  "(\<exists>!k. has_origin sample_world Possible_Tree k) \<and> has_origin sample_world Possible_Tree Potential_Being \<and>
    has_origin with_second_tree Possible_Tree Produced_Being \<and> in_scope with_second_tree Possible_Tree \<and>
    has_fitting_feature (illustration with_second_tree) Possible_Tree \<and> \<not> has_fitting_feature (illustration sample_world) Possible_Tree"
proof -
  have direct: "in_scope sample_world Possible_Tree" and potential: "merely_possible sample_world Possible_Tree"
    using possible_tree_before_production by auto
  have actual: "exists_here with_second_tree Possible_Tree" and later: "in_scope with_second_tree Possible_Tree"
    and production: "produces with_second_tree First Possible_Tree"
    by (simp_all add: with_second_tree_def sample_world_def)
  have good: "has_fitting_feature (illustration with_second_tree) Possible_Tree"
    using actual second_tree.attr.actual_attributes[of Possible_Tree] by simp
  from direct potential later good production sample_possible_goodness[of Possible_Tree]
    sample_system.direct_iff_unique_origin[of Possible_Tree] show ?thesis by auto
qed

text \<open>I.1, II.4 and XXIX. The three cases can be stated using only actual
  existence, capacity for existence and production at the selected stage.\<close>
fun fits_status where
  "fits_status W x First_Being \<longleftrightarrow> exists_here W x \<and> \<not> (\<exists>source. produces W source x)"
| "fits_status W x Produced_Being \<longleftrightarrow> (\<exists>source. produces W source x)"
| "fits_status W x Potential_Being \<longleftrightarrow> merely_possible W x"

theorem unnamed_status_partition_iff:
  assumes scope: "adequate (in_scope W) (can_exist W)"
      and actual_real: "\<And>x. exists_here W x \<Longrightarrow> can_exist W x"
  shows "(\<forall>x. in_scope W x \<longleftrightarrow> (\<exists>!k. fits_status W x k)) \<longleftrightarrow>
    (\<forall>c x. produces W c x \<longrightarrow> exists_here W x)"
proof -
  have scope': "in_scope W x \<longleftrightarrow> can_exist W x" for x using scope unfolding adequate_def by auto
  have pointwise: "(in_scope W x \<longleftrightarrow> (\<exists>!k. fits_status W x k)) \<longleftrightarrow>
      ((\<exists>c. produces W c x) \<longrightarrow> exists_here W x)" for x
    using actual_real[of x]
    by (cases "exists_here W x"; cases "can_exist W x"; cases "\<exists>c. produces W c x";
        simp add: scope' unique_origin_cases world_potential_def)
  show ?thesis using pointwise by blast
qed

context metaphysical_system
begin

theorem fits_status_iff_has_origin: "fits_status W x k \<longleftrightarrow> has_origin W x k"
  using source_identification first_actual
  by (cases k) (auto simp: world_unproduced_def)

theorem scope_iff_unique_status: "in_scope W x \<longleftrightarrow> (\<exists>!k. fits_status W x k)"
  using unnamed_status_partition_iff[OF scope.real_being_adequate[OF catalogue] scope.actual_has_essence] production by blast

text \<open>I.1, II.4 and LIV.1. Suppose a thinker represents x as an entity although
  x does not actually exist. Its capacity for existence decides whether it
  belongs to the subject matter of metaphysics.\<close>
theorem status_of_nonactual_object_of_thought:
  assumes "presented x" "\<not> exists_here W x"
  shows "(in_scope W x \<longleftrightarrow> merely_possible W x) \<and> (is_thought_construct W x \<longleftrightarrow> \<not> can_exist W x)"
  using assms scope.real_being_adequate[OF catalogue] intentional[of x]
  unfolding adequate_def world_potential_def by blast

end

theorem (in world_communication) dependence_iff_four_roles:
  "depends_on W item source \<longleftrightarrow>
    (materially_supports W source item \<or> gives_form_to W source item) \<or>
     produces W source item \<or> is_end_for W source item"
  using proper_cause_iff_received_dependence[of source item] unfolding proper_cause_def by blast

text \<open>The size of this tree is a particular feature. Its bearer and its
  producer are distinct in the finite interpretation.\<close>
theorem bearer_can_differ_from_producer:
  "\<exists>feature bearer producer. is_borne_by sample_world feature bearer \<and>
    depends_on sample_world feature bearer \<and> produces sample_world producer feature \<and>
    \<not> produces sample_world bearer feature \<and> producer \<noteq> bearer"
proof -
  have borne: "is_borne_by sample_world Size Tree" by (simp add: sample_world_def)
  obtain k producer where event: "occurs k 0" "proceeds_from k producer" "exercise_term k = Size"
    using sample_has_distinct_sources_of_quantity by blast
  have produced: "produces sample_world producer Size" using sample_system.realizes event by blast
  from borne produced sample_system.origin_of_inhering_accident[OF borne] sample_has_distinct_sources_of_quantity
    show ?thesis by blast
qed

end
