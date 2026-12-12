theory Integrated_Being
  imports Integrated_World Possible_Essence Substances28
begin

text \<open>A circumstance can contain something capable of being produced without containing a production
  of it. When a production does occur, the first argument identifies the producer and the second
  identifies the product.\<close>
locale world_being_laws =
  reading: possible_essence "in_scope W" "can_exist W" "is_thought_construct W" "w_aggregate W"
    "w_substance W" "w_immaterial W" "w_categorized W" "can_exist W" "exists_here W" "w_god W"
  for W :: "'a suarez_world" +
  assumes catalogue: "\<exists>p. adequate (in_scope W) (reading.covers p)"
    and producible_real: "w_producible W x \<Longrightarrow> can_exist W x"
    and intelligible_as_possible: "w_producible W x \<Longrightarrow> conceived_as_possible W x"
    and reason_only: "is_thought_construct W x \<Longrightarrow> \<not> can_exist W x"
    and source_actual: "exists_here W (w_god W)"
    and source_unproducible: "\<not> w_producible W (w_god W)"
    and actual_creature_has_cause: "exists_here W x \<Longrightarrow> x \<noteq> w_god W \<Longrightarrow> \<exists>a. produces W a x"
    and production: "produces W a x \<Longrightarrow> exists_here W x \<and> w_producible W x"
begin

text \<open>XXVIII.1 §§3–8, 13–17 and XXVIII.2 §7. Among things that actually exist, a thing that can be
  produced has a producer. Restricting the domain to actual things matters to the argument.\<close>
theorem actual_being_by_origin:
  assumes actual: "exists_here W x"
  shows "(w_producible W x \<longleftrightarrow> (\<exists>a. produces W a x)) \<and>
    ((x = w_god W) \<longleftrightarrow> \<not> (\<exists>a. produces W a x)) \<and>
    (w_producible W x \<or> x = w_god W) \<and> \<not> (w_producible W x \<and> x = w_god W)"
proof -
  have received: "w_producible W x \<longleftrightarrow> (\<exists>a. produces W a x)"
    using actual actual_creature_has_cause production source_unproducible by metis
  have independent: "(x = w_god W) \<longleftrightarrow> \<not> (\<exists>a. produces W a x)"
    using actual actual_creature_has_cause production source_unproducible by metis
  have partition: "(w_producible W x \<or> x = w_god W) \<and> \<not> (w_producible W x \<and> x = w_god W)"
    by (rule exhaustive_in_substantial_perfection[where DependsOn="\<lambda>y a. produces W a y"
      and FinitePerfection="w_producible W" and InfinitePerfection="\<lambda>y. y = w_god W",
      OF received independent])
  from received independent partition show ?thesis by blast
qed

text \<open>I.1 §26, II.4 §§3–5, 9–12 and XXXI.2 §§1–4. Consider something that can be produced but
  currently has no producer. The argument puts it in scope and classifies it as merely possible.\<close>
theorem unproduced_producible_in_world:
  assumes can: "w_producible W x" and unproduced: "\<not> (\<exists>a. produces W a x)"
  shows "in_scope W x \<and> merely_possible W x \<and> conceived_as_possible W x \<and>
    \<not> is_thought_construct W x \<and> x \<noteq> w_god W \<and> \<not> adequate (in_scope W) (exists_here W)"
proof -
  have requires: "exists_here W x \<longrightarrow> (\<exists>a. produces W a x)"
    using actual_being_by_origin can by blast
  have reading: "in_scope W x \<and> reading.potential_only x \<and> conceived_as_possible W x \<and> \<not> is_thought_construct W x"
    apply (rule reading.unproduced_creature_in_scope[where produced_by="\<lambda>y a. produces W a y"
      and can_be_produced="w_producible W"])
    using catalogue requires unproduced can intelligible_as_possible producible_real reason_only by auto
  have scope: "adequate (in_scope W) (can_exist W)" using reading.real_being_adequate[OF catalogue] .
  have narrow: "\<not> adequate (in_scope W) (exists_here W)"
    using reading.actual_existence_too_narrow[OF scope, of x] reading by blast
  from reading narrow can source_unproducible show ?thesis
    unfolding world_potential_def reading.potential_only_def by auto
qed

text \<open>Lacking a producer here is insufficient for causal independence. A merely possible tree has no
  actual producer in the circumstance under discussion.\<close>
theorem nonactual_producible_limits_aseity_test:
  assumes can: "w_producible W x" and absent: "\<not> exists_here W x"
  shows "in_scope W x \<and> merely_possible W x \<and> \<not> (\<exists>a. produces W a x) \<and>
    \<not> (\<forall>y. can_exist W y \<longrightarrow> (\<not> (\<exists>a. produces W a y)) \<longrightarrow> y = w_god W)"
proof -
  have no_production: "\<not> (\<exists>a. produces W a x)" using absent production by blast
  with unproduced_producible_in_world[OF can no_production] producible_real[OF can] show ?thesis by blast
qed

theorem nominal_being_by_origin_or_potential:
  "can_exist W x \<longleftrightarrow> x = w_god W \<or> (\<exists>a. produces W a x) \<or> merely_possible W x"
proof -
  have partition: "can_exist W x \<longleftrightarrow> exists_here W x \<or> merely_possible W x"
    using reading.actual_or_potential[of x] unfolding reading.potential_only_def world_potential_def .
  have actual: "exists_here W x \<longleftrightarrow> x = w_god W \<or> (\<exists>a. produces W a x)"
    using actual_being_by_origin[of x] source_actual production by auto
  from partition actual show ?thesis by blast
qed

end

interpretation sample_being: world_being_laws sample_world
  apply unfold_locales
  apply (simp_all add: sample_world_def)
  apply (intro exI[of _ Size], simp)
  apply force
  apply (intro exI[of _ Real_Being], simp add: adequate_def subject_matter.covers.simps)
  by auto

theorem possible_tree_before_production:
  "in_scope sample_world Possible_Tree \<and> merely_possible sample_world Possible_Tree \<and>
   conceived_as_possible sample_world Possible_Tree \<and> \<not> is_thought_construct sample_world Possible_Tree \<and>
   Possible_Tree \<noteq> w_god sample_world \<and> \<not> adequate (in_scope sample_world) (exists_here sample_world)"
  by (rule sample_being.unproduced_producible_in_world) (simp_all add: sample_world_def)

end
