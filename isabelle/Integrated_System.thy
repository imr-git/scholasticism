theory Integrated_System
  imports Integrated_Being Integrated_Causes Integrated_Attributes Integrated_Accidents Integrated_Change
begin

locale metaphysical_system =
  scope: possible_essence "in_scope W" "can_exist W" "is_thought_construct W" "w_aggregate W"
    "w_substance W" "w_immaterial W" "w_categorized W" "can_exist W" "exists_here W" "w_god W" +
  causal: world_communication W principle gives +
  attr: attribute_laws W A
  for W :: "'a suarez_world" and A :: "'a world_attributes" and principle gives +
  fixes origin :: "'b \<Rightarrow> 'a \<Rightarrow> bool" and dst :: "'b \<Rightarrow> 'a" and exercise_at :: "'b \<Rightarrow> bool"
    and presented :: "'a \<Rightarrow> bool" and apt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes realizes: "produces W c x \<longleftrightarrow> (\<exists>k. exercise_at k \<and> origin k c \<and> dst k = x)"
      and common: "common_ancestry W"
      and catalogue: "\<exists>p. adequate (in_scope W) (scope.covers p)"
      and aptitude_real: "w_producible W x \<Longrightarrow> can_exist W x"
      and intelligibility: "w_producible W x \<Longrightarrow> conceived_as_possible W x"
      and first_actual: "exists_here W (w_god W)"
      and first_unproducible: "\<not> w_producible W (w_god W)"
      and production: "produces W c x \<Longrightarrow> exists_here W x \<and> w_producible W x"
      and intentional: "is_thought_construct W x \<longleftrightarrow> presented x \<and> \<not> can_exist W x"
      and inherent: "is_borne_by W f s \<Longrightarrow> exists_here W f \<and> exists_here W s \<and> \<not> w_substance W f \<and> apt f s"
      and support: "is_borne_by W f s \<Longrightarrow> materially_supports W s f"
      and actual_producer: "produces W c x \<Longrightarrow> exists_here W c"
begin

sublocale order: totality_laws W "\<lambda>S. \<exists>c x. c \<notin> S \<and> x \<in> S \<and> produces W c x"
  by (rule collection_of_common_source[OF actual_producer common first_actual])
     (use production first_unproducible in \<open>auto simp: world_unproduced_def\<close>)

sublocale indexed: world_actions W principle gives snd "\<lambda>p. dst (fst p)"
    "\<lambda>p. exercise_at (fst p) \<and> origin (fst p) (snd p)"
  by unfold_locales (auto simp: realizes)

lemma exercised_dependence:
  assumes "exercise_at k" "origin k c"
  shows "depends_on W (dst k) c"
  using indexed.producer_and_received_being[of "(k,c)"] assms by simp

theorem source_identification:
  "(\<forall>x. exists_here W x \<longrightarrow> production_path W (w_god W) x) \<and>
   (\<forall>x. exists_here W x \<longrightarrow> (world_unproduced W x \<longleftrightarrow> x = w_god W))"
proof -
  have inhabited: "\<exists>x. exists_here W x" using first_actual by blast
  obtain g where reaches: "\<forall>x. exists_here W x \<longrightarrow> production_path W g x"
    and unique: "\<forall>x. exists_here W x \<longrightarrow> (world_unproduced W x \<longleftrightarrow> x = g)"
    using order.one_source_in_order[OF common inhabited] by blast
  have "world_unproduced W (w_god W)" using production first_unproducible
    unfolding world_unproduced_def by blast
  then have "w_god W = g" using unique first_actual by blast
  with reaches unique show ?thesis by simp
qed

sublocale being: world_being_laws W
  apply unfold_locales
  using catalogue aptitude_real intelligibility intentional first_actual first_unproducible
    production source_identification unfolding world_unproduced_def by blast+

sublocale accidents: accident_laws W apt presented
  apply unfold_locales
  using scope.actual_has_essence scope.real_being_adequate[OF catalogue] intentional inherent
    support causal.proper_cause_iff_received_dependence unfolding proper_cause_def by blast+

theorem direct_scope_by_origin:
  "in_scope W x \<longleftrightarrow> x = w_god W \<or>
    (\<exists>k c. exercise_at k \<and> origin k c \<and> dst k = x \<and> depends_on W x c \<and> has_fitting_feature A x) \<or> merely_possible W x"
proof -
  have scope: "in_scope W x \<longleftrightarrow> can_exist W x" using scope.real_being_adequate_of_tests[OF catalogue]
    unfolding adequate_def by blast
  have produced: "(\<exists>c. produces W c x) \<longleftrightarrow>
      (\<exists>k c. exercise_at k \<and> origin k c \<and> dst k = x \<and> depends_on W x c \<and> has_fitting_feature A x)"
    proof
    assume "\<exists>c. produces W c x"
    then obtain c where edge: "produces W c x" by blast
    then obtain k where act: "exercise_at k" "origin k c" "dst k = x" using realizes by blast
    have "has_fitting_feature A x" using production[OF edge] attr.actual_attributes[of x] by blast
    with act exercised_dependence[OF act(1,2)] show "\<exists>k c. exercise_at k \<and> origin k c \<and> dst k = x \<and> depends_on W x c \<and> has_fitting_feature A x" by auto
  next
    assume "\<exists>k c. exercise_at k \<and> origin k c \<and> dst k = x \<and> depends_on W x c \<and> has_fitting_feature A x"
    with realizes show "\<exists>c. produces W c x" by blast
  qed
  from scope produced being.nominal_being_by_origin_or_potential[of x] show ?thesis by blast
qed

theorem origin_of_inhering_accident:
  assumes h: "is_borne_by W f b"
  shows "in_scope W f \<and> materially_supports W b f \<and> depends_on W f b \<and>
    (\<exists>k c. exercise_at k \<and> origin k c \<and> dst k = f \<and> depends_on W f c)"
proof -
  note received = accidents.inhering_accident_and_subject[OF h]
  have actual: "exists_here W f" and other: "f \<noteq> w_god W"
    using inherent[OF h] scope.god_substance by auto
  obtain c where edge: "produces W c f" using being.actual_creature_has_cause[OF actual other] by blast
  from edge realizes obtain k where k: "exercise_at k" "origin k c" "dst k = f" by blast
  from received k exercised_dependence[OF k(1,2)] show ?thesis by auto
qed

end

interpretation sample_attributes: attribute_laws sample_world "illustration sample_world"
  using circumstance_attribute_laws[of False] by simp

interpretation sample_system: metaphysical_system sample_world "illustration sample_world"
    "proper_cause sample_world" "\<lambda>x y. depends_on sample_world y x"
    proceeds_from exercise_term "\<lambda>k. occurs k 0" presented_as_being size_aptitude
  apply unfold_locales
  apply (rule efficient_iff_exercised[where t=0, unfolded at_generation_is_sample])
  apply (rule sample_common_ancestry)
  apply (rule sample_being.catalogue)
  apply (rule sample_being.producible_real, assumption)
  apply (rule sample_being.intelligible_as_possible, assumption)
  apply (rule sample_being.source_actual)
  apply (rule sample_being.source_unproducible)
  apply (rule sample_being.production, assumption)
  apply (rule sample_accidents.intentional)
  apply (rule sample_accidents.reception, assumption)
  apply (rule sample_accidents.support, assumption)
  by (rule sample_order.actual_producer, assumption)

theorem sample_has_distinct_sources_of_quantity:
  "materially_supports sample_world Tree Size \<and> \<not> produces sample_world Tree Size \<and>
    (\<exists>k c. occurs k 0 \<and> proceeds_from k c \<and> exercise_term k = Size \<and> depends_on sample_world Size c)"
  using sample_system.origin_of_inhering_accident[of Size Tree] by (simp add: sample_world_def)

theorem concurrence_in_one_order:
  "\<exists>k. occurs k 0 \<and> exercise_term k = Fruit \<and> proceeds_from k First \<and> proceeds_from k Tree \<and>
       depends_on sample_world Fruit First \<and> depends_on sample_world Fruit Tree \<and>
       production_path sample_world First Tree"
proof -
  obtain k where k: "occurs k 0" "exercise_term k = Fruit" "proceeds_from k First" "proceeds_from k Tree"
    using fruit_generation_witness unfolding from_tree_def by blast
  have path: "production_path sample_world First Tree"
    using sample_system.source_identification by (simp add: sample_world_def)
  with k sample_system.exercised_dependence[OF k(1,3)] sample_system.exercised_dependence[OF k(1,4)]
    show ?thesis by auto
qed

end
