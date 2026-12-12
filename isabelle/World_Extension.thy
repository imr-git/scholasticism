theory World_Extension
  imports Integrated_System
begin

text \<open>These fifteen conditions use only the world record. In particular, they
  quantify over neither action indices nor interpretations of the attributes.\<close>

locale world_basis =
  fixes W :: "'a suarez_world"
  assumes scope: "adequate (in_scope W) (can_exist W)"
    and source_substance: "w_substance W (w_god W)"
    and source_outside_categories: "\<not> w_categorized W (w_god W)"
    and feature: "\<exists>x. in_scope W x \<and> \<not> w_substance W x"
    and aggregate: "\<exists>x. w_aggregate W x \<and> \<not> in_scope W x"
    and actual_real: "exists_here W x \<Longrightarrow> can_exist W x"
    and producible_real: "w_producible W x \<Longrightarrow> can_exist W x"
    and intelligibility: "w_producible W x \<Longrightarrow> conceived_as_possible W x"
    and intentional: "is_thought_construct W x \<Longrightarrow> \<not> can_exist W x"
    and source_actual: "exists_here W (w_god W)"
    and source_unproducible: "\<not> w_producible W (w_god W)"
    and ancestry: "common_ancestry W"
    and endpoints: "produces W c x \<Longrightarrow> exists_here W c \<and> exists_here W x \<and> w_producible W x"
    and contribution: "proper_cause W c x \<longleftrightarrow> depends_on W x c"
    and inherence: "is_borne_by W f b \<Longrightarrow>
      exists_here W f \<and> exists_here W b \<and> \<not> w_substance W f \<and> materially_supports W b f"

text \<open>Necessity applies to every action type carried by the original system.\<close>

theorem (in metaphysical_system) world_basis_necessary: "world_basis W"
  apply unfold_locales
  apply (rule scope.real_being_adequate[OF catalogue])
  apply (rule scope.god_substance)
  apply (rule scope.god_outside_categories)
  apply (rule scope.real_accident)
  apply (rule scope.aggregate_witness)
  apply (rule scope.actual_has_essence, assumption)
  apply (rule aptitude_real, assumption)
  apply (rule intelligibility, assumption)
  subgoal for x using intentional[of x] by blast
  apply (rule first_actual)
  apply (rule first_unproducible)
  apply (rule common)
  subgoal for c x using actual_producer[of c x] production[of c x] by blast
  apply (rule causal.proper_cause_iff_received_dependence)
  subgoal for f b using inherent[of f b] support[of f b] by blast
  done

definition expansion_attributes :: "'a suarez_world \<Rightarrow> 'a world_attributes" where
  "expansion_attributes W =
     \<lparr>attr_divided = (\<lambda>_. False), attr_divisible = (\<lambda>_. True),
      attr_representable = (\<lambda>_ _. True), attr_fitting = (\<lambda>x _. exists_here W x),
      attr_suited = (\<lambda>_ _. True)\<rparr>"

context world_basis
begin

sublocale base_scope: possible_essence "in_scope W" "can_exist W" "is_thought_construct W"
    "w_aggregate W" "w_substance W" "w_immaterial W" "w_categorized W"
    "can_exist W" "exists_here W" "w_god W"
  apply unfold_locales
  subgoal using actual_real[OF source_actual] scope unfolding adequate_def by blast
  apply (rule source_substance)
  apply (rule source_outside_categories)
  apply (rule feature)
  apply (rule aggregate)
  by (rule actual_real, assumption)

sublocale base_communication: world_communication W "proper_cause W" "proper_cause W"
  by unfold_locales (use contribution in auto)

sublocale base_attributes: attribute_laws W "expansion_attributes W"
  by unfold_locales (use source_actual in \<open>auto simp: expansion_attributes_def\<close>)

text \<open>Each product indexes one act, and every producer of that product can
  participate in the same act.\<close>
sublocale expansion: metaphysical_system W "expansion_attributes W" "proper_cause W" "proper_cause W"
    "\<lambda>k c. produces W c k" id "\<lambda>k. \<exists>c. produces W c k" "is_thought_construct W" "is_borne_by W"
  apply unfold_locales
  subgoal by auto
  apply (rule ancestry)
  subgoal
    by (intro exI[of _ Real_Being])
       (use scope in \<open>simp add: adequate_def subject_matter.covers.simps\<close>)
  apply (rule producible_real, assumption)
  apply (rule intelligibility, assumption)
  apply (rule source_actual)
  apply (rule source_unproducible)
  subgoal for c x using endpoints[of c x] by blast
  subgoal for x using intentional[of x] by blast
  subgoal for f b using inherence[of f b] by blast
  subgoal for f b using inherence[of f b] by blast
  subgoal for c x using endpoints[of c x] by blast
  done

end

theorem world_admits_system_iff:
  fixes W :: "'a suarez_world"
  shows "(\<exists>A principle gives. \<exists>origin::'a \<Rightarrow> 'a \<Rightarrow> bool. \<exists>dst exercise presented apt.
      metaphysical_system W A principle gives origin dst exercise presented apt) \<longleftrightarrow> world_basis W"
proof
  assume "\<exists>A principle gives. \<exists>origin::'a \<Rightarrow> 'a \<Rightarrow> bool. \<exists>dst exercise presented apt.
      metaphysical_system W A principle gives origin dst exercise presented apt"
  then obtain A principle gives origin dst exercise presented apt
    where "metaphysical_system W A principle gives (origin :: 'a \<Rightarrow> 'a \<Rightarrow> bool) dst exercise presented apt"
    by blast
  then show "world_basis W" by (rule metaphysical_system.world_basis_necessary)
next
  assume "world_basis W"
  then interpret b: world_basis W .
  show "\<exists>A principle gives. \<exists>origin::'a \<Rightarrow> 'a \<Rightarrow> bool. \<exists>dst exercise presented apt.
      metaphysical_system W A principle gives origin dst exercise presented apt"
    using b.expansion.metaphysical_system_axioms by blast
qed

end
