theory Aquinas_TheWorldsBeginningAsAnArticleOfFaith
  imports Aquinas_PossibilityMotionAndTheFirstInstant
begin

lemma explaining_the_world_by_an_efficient_cause_implies_a_first_time_only_if_every_made_thing_has_one:
  fixes world :: "'kind"
    and efficientCause made firstTime :: "'kind \<Rightarrow> bool"
  assumes "efficientCause world"
    "\<forall> x. efficientCause x \<longrightarrow> made x"
    "\<forall> x. made x \<longrightarrow> firstTime x"
  shows "made world \<and> firstTime world"
  using assms by blast

lemma excluding_a_prior_material_yields_a_temporal_beginning_only_with_an_additional_reading_of_from_nothing:
  fixes world :: "'person"
    and fromMaterial :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and existsAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> m. \<not> fromMaterial world m"
    "\<forall> t. existsAt world t"
  shows "(\<not> (\<exists> m. fromMaterial world m)) \<and> \<not> ((\<not> (\<exists> m. fromMaterial world m)) \<longrightarrow> (\<exists> t. \<not> existsAt world t))"
  using denial_of_preexisting_material_does_not_entail_a_time_at_which_the_effect_was_absent[where effect=world and fromMaterial=fromMaterial and present=existsAt, OF assms] by blast

lemma extending_the_timing_of_an_artisans_deliberation_to_every_intellectual_cause_makes_its_product_temporal:
  fixes god artisan :: "'person"
    and world :: "'kind"
    and intellectual deliberates :: "'person \<Rightarrow> bool"
    and makes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and firstTime :: "'kind \<Rightarrow> bool"
  assumes "intellectual artisan \<and> intellectual god"
    "\<forall> p. intellectual p \<longrightarrow> deliberates p"
    "makes god world"
    "\<forall> p w. deliberates p \<longrightarrow> makes p w \<longrightarrow> firstTime w"
  shows "deliberates artisan \<and> firstTime world"
  using assms by blast

lemma the_recent_origin_of_a_skill_or_settlement_implies_a_recent_world_only_on_a_globalizing_assumption:
  fixes craft settlement :: "'kind"
    and startsLocally :: "'kind \<Rightarrow> bool"
    and worldBegan :: "bool"
  assumes "startsLocally craft \<and> startsLocally settlement"
    "\<forall> x. startsLocally x \<longrightarrow> worldBegan"
  shows "worldBegan \<and> ((\<not> worldBegan) \<longrightarrow> \<not> (\<forall> x. startsLocally x \<longrightarrow> worldBegan))"
  using assms by blast

lemma excluding_a_creatures_equality_with_god_in_duration_excludes_beginninglessness_only_if_it_would_confer_such_equality:
  fixes world god :: "'kind"
    and withoutBeginning :: "'kind \<Rightarrow> bool"
    and duration :: "'kind \<Rightarrow> 'kind"
  assumes "duration world \<noteq> duration god"
    "\<forall> x. withoutBeginning x \<longrightarrow> duration x = duration god"
  shows "\<not> withoutBeginning world \<and> world \<noteq> god"
  using assms by metis

lemma the_presence_of_today_rules_out_a_passage_with_infinitely_many_intervening_days_if_a_completed_passage_must_have_finite_length:
  fixes today :: "'kind"
    and completedTraversal infiniteBetween :: "'kind \<Rightarrow> bool"
  assumes "completedTraversal today"
    "\<forall> x. completedTraversal x \<longrightarrow> \<not> infiniteBetween x"
  shows "\<not> infiniteBetween today \<and> \<not> (completedTraversal today \<and> infiniteBetween today)"
  using assms by blast

lemma ruling_out_an_infinite_chain_of_jointly_required_causes_excludes_an_infinite_genealogy_only_if_the_two_orders_coincide:
  fixes births :: "'kind"
    and unboundedGenealogy jointlyRequiredRegress :: "'kind \<Rightarrow> bool"
  assumes "\<not> jointlyRequiredRegress births"
    "\<forall> s. unboundedGenealogy s \<longrightarrow> jointlyRequiredRegress s"
  shows "\<not> unboundedGenealogy births \<and> \<not> (unboundedGenealogy births \<and> \<not> jointlyRequiredRegress births)"
  using assms by blast

lemma distinct_surviving_souls_from_an_unbounded_human_past_would_exceed_each_fixed_finite_count:
  fixes census :: "nat \<Rightarrow> 'kind"
    and count :: "'kind \<Rightarrow> nat"
  assumes "\<forall> n. n \<le> count (census n)"
  shows "\<not> (\<exists> b. \<forall> n. count (census n) \<le> b)"
  proof
  assume "\<exists>b. \<forall>n. count (census n) \<le> b"
  then obtain b where b: "\<forall>n. count (census n) \<le> b" by blast
  have "Suc b \<le> count (census (Suc b))" using assms by blast
  also have "... \<le> b" using b by blast
  finally show False by simp
qed

lemma gregorys_example_distinguishes_revelation_of_a_past_beginning_from_an_eyewitness_report:
  fixes moses :: "'person"
    and beginning :: "'kind"
    and witnessed reports :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and revealed :: "'kind \<Rightarrow> bool"
  assumes "\<not> witnessed moses beginning"
    "revealed beginning"
    "\<forall> e. revealed e \<longrightarrow> reports moses e"
  shows "(reports moses beginning \<and> \<not> witnessed moses beginning) \<and> \<not> (\<forall> e. reports moses e \<longrightarrow> witnessed moses e)"
  using assms by blast

lemma agreement_on_what_a_kind_is_does_not_by_itself_determine_when_instances_of_that_kind_first_exist:
  fixes earlier later :: "'person"
    and essence :: "'person \<Rightarrow> 'kind"
    and start :: "'person \<Rightarrow> nat"
  assumes "essence earlier = essence later"
    "start earlier < start later"
  shows "(essence earlier = essence later \<and> start earlier \<noteq> start later) \<and> \<not> (\<forall> x y. essence x = essence y \<longrightarrow> start x = start y)"
  using assms by (metis less_irrefl)

lemma the_nonnecessity_of_a_chosen_duration_and_the_abstraction_of_the_kind_leave_revelation_as_the_stated_ground:
  fixes beginning :: "'kind"
    and fromEssence fromNecessaryWill demonstrated revealed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. demonstrated x \<longrightarrow> fromEssence x \<or> fromNecessaryWill x"
    "\<not> fromEssence beginning"
    "\<not> fromNecessaryWill beginning"
    "revealed beginning"
  shows "(revealed beginning \<and> \<not> demonstrated beginning) \<and> \<not> (\<forall> x. revealed x \<longrightarrow> demonstrated x)"
  using the_temporal_beginning_is_received_in_faith[where beginning=beginning and fromEssence=fromEssence and fromNecessaryWill=fromNecessaryWill and demonstrated=demonstrated and revealed=revealed, OF assms] by blast

lemma gregorys_seed_analogy_blocks_an_inference_from_present_appearance_to_impossibility_without_demonstrating_resurrection:
  fixes seed tree :: "'kind"
    and hasCapacity hasMatureForm :: "'kind \<Rightarrow> bool"
  assumes "hasCapacity seed \<and> \<not> hasMatureForm seed"
    "hasMatureForm tree"
  shows "(hasCapacity seed \<and> seed \<noteq> tree) \<and> \<not> (\<forall> x. \<not> hasMatureForm x \<longrightarrow> \<not> hasCapacity x)"
  using the_trees_visible_growth_can_follow_from_a_seed_without_the_tree_having_been_present_in_its_full_size[where seed=seed and matureTree=tree and hasTreeCapacity=hasCapacity and hasMatureForm=hasMatureForm, OF assms] assms(1) by blast

lemma the_always_present_footprint_distinguishes_a_causal_source_from_an_earlier_instant:
  fixes presses footprint :: "'kind \<Rightarrow> bool"
    and causedByFoot :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. presses t"
    "\<forall> t. presses t \<longrightarrow> footprint t \<and> causedByFoot t"
  shows "(\<forall> t. footprint t \<and> causedByFoot t) \<and> \<not> (\<exists> t. presses t \<and> \<not> footprint t)"
  using assms by blast

lemma a_prior_agent_is_required_in_successive_production_but_an_instantaneous_effect_can_coexist_with_its_cause:
  fixes motion illumination :: "'kind"
    and agentTime effectTime :: "'kind \<Rightarrow> nat"
  assumes "agentTime motion < effectTime motion"
    "agentTime illumination = effectTime illumination"
  shows "(agentTime motion < effectTime motion \<and> agentTime illumination = effectTime illumination) \<and> \<not> (\<forall> x. agentTime x < effectTime x)"
  using assms by (metis less_irrefl)

lemma ex_nihilo_as_the_absence_of_material_leaves_the_time_of_a_caused_world_open:
  fixes world :: "'person"
    and materialFor :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> m. \<not> materialFor world m"
    "\<forall> t. present world t"
  shows "(\<not> (\<exists> m. materialFor world m) \<and> \<not> (\<exists> t. \<not> present world t)) \<and> \<not> (\<forall> x. (\<not> (\<exists> m. materialFor x m)) \<longrightarrow> (\<exists> t. \<not> present x t))"
  using denial_of_preexisting_material_does_not_entail_a_time_at_which_the_effect_was_absent[where effect=world and fromMaterial=materialFor and present=present, OF assms] by blast

lemma a_search_that_precedes_a_decision_can_explain_an_artisans_delay_without_explaining_a_divine_act:
  fixes artisan god :: "'person"
    and intelligent searchesForPlan passesToConclusion :: "'person \<Rightarrow> bool"
  assumes "intelligent artisan \<and> searchesForPlan artisan"
    "intelligent god \<and> \<not> passesToConclusion god"
    "\<forall> a. searchesForPlan a \<longrightarrow> passesToConclusion a"
  shows "(passesToConclusion artisan \<and> \<not> searchesForPlan god) \<and> \<not> (\<forall> a. intelligent a \<longrightarrow> searchesForPlan a)"
  using assms by blast

lemma alternating_habitation_and_abandonment_allow_many_local_beginnings_without_a_date_for_the_whole_world:
  fixes occupied :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. \<not> occupied (2*n) \<and> occupied (2*n+1)"
  shows "(\<forall> n. \<not> occupied (2*n) \<and> occupied (2*n+1)) \<and> \<not> (\<exists> b. \<forall> n. b \<le> n \<longrightarrow> occupied (2*n))"
  using assms by (meson order_refl)

lemma successive_duration_with_no_first_moment_is_still_distinguished_from_wholly_simultaneous_eternity:
  fixes cosmic divine :: "'kind"
    and withoutBeginning successive :: "'kind \<Rightarrow> bool"
  assumes "withoutBeginning cosmic \<and> withoutBeginning divine"
    "successive cosmic"
    "\<not> successive divine"
  shows "(withoutBeginning cosmic \<and> cosmic \<noteq> divine) \<and> \<not> (\<forall> x y. withoutBeginning x \<longrightarrow> withoutBeginning y \<longrightarrow> x = y)"
  using succession_distinguishes_time_from_eternity[where time=cosmic and eternity=divine and successive=successive, OF assms(2,3)] assms(1) by blast

lemma every_designated_past_day_can_lie_finitely_far_from_today_without_a_farthest_past_day:
  fixes distanceToToday :: "nat \<Rightarrow> nat"
  assumes "\<forall> n. distanceToToday n = n"
  shows "(\<forall> n. distanceToToday n = n) \<and> \<not> (\<exists> bound. \<forall> n. distanceToToday n \<le> bound)"
  proof -
  have no: "\<not> (\<exists>b. \<forall>n. distanceToToday n \<le> b)"
  proof
    assume "\<exists>b. \<forall>n. distanceToToday n \<le> b"
    then obtain b where bound: "\<forall>n. distanceToToday n \<le> b" by blast
    have "distanceToToday (Suc b) \<le> b" using bound by blast
    then show False using assms by simp
  qed
  show ?thesis using no assms by blast
qed

lemma a_replacement_hammer_can_act_when_its_predecessor_is_absent_unlike_the_staff_in_a_currently_required_order:
  fixes oldHammer currentHammer hand :: "'person"
    and strike push :: "'kind"
    and presentAt neededFor :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "(presentAt currentHammer strike \<and> \<not> presentAt oldHammer strike) \<and> neededFor hand push"
    "\<forall> a e. neededFor a e \<longrightarrow> presentAt a e"
  shows "(presentAt currentHammer strike \<and> \<not> neededFor oldHammer strike) \<and> presentAt hand push"
  using assms by blast

lemma an_eternally_existing_creature_need_not_be_a_human_and_so_does_not_require_eternal_human_generation:
  fixes angel human :: "'person"
    and creature beginningless belongsToHumanKind :: "'person \<Rightarrow> bool"
  assumes "creature angel \<and> beginningless angel \<and> \<not> belongsToHumanKind angel"
    "creature human \<and> belongsToHumanKind human"
    "\<forall> x. belongsToHumanKind x \<longrightarrow> \<not> beginningless x"
  shows "(\<not> beginningless human \<and> (\<exists> x. creature x \<and> beginningless x)) \<and> \<not> (\<forall> x. creature x \<longrightarrow> \<not> beginningless x)"
  using assms by blast

lemma reporting_an_accidental_infinity_of_souls_is_distinct_from_endorsing_it_as_the_authors_own_thesis:
  fixes ghazali ibnSina :: "'person"
    and infiniteSouls :: "'kind"
    and expounds objectsTo :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and namedHolder :: "'kind \<Rightarrow> 'person"
  assumes "expounds ghazali infiniteSouls"
    "objectsTo ghazali infiniteSouls"
    "namedHolder infiniteSouls = ibnSina"
    "ghazali \<noteq> ibnSina"
  shows "(expounds ghazali infiniteSouls \<and> objectsTo ghazali infiniteSouls) \<and> (namedHolder infiniteSouls = ibnSina \<and> \<not> (\<forall> p c. expounds p c \<longrightarrow> namedHolder c = p))"
  using assms by metis

end
