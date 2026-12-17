theory Aquinas_IsidoresForeknowledgeAndTheTwoGradesOfKnowledgeOfNaturalThings
  imports Aquinas_AbrahamLazarusAndTheDifferentKnowledgeOfPeersAndAngels Lombard_Angelic_Grace_And_Power_Arguments
begin

lemma knowing_a_spirit_and_its_possession_of_a_representation_does_not_confer_its_entire_representational_content:
  fixes angel :: "'spirit"
    and oak :: "'item"
    and knowsSpirit :: "'spirit \<Rightarrow> bool"
    and represented :: "'spirit \<Rightarrow> 'item \<Rightarrow> bool"
    and knowsNature :: "'item \<Rightarrow> bool"
  assumes "knowsSpirit angel"
    "represented angel oak"
    "\<not> knowsNature oak"
  shows "(\<exists> s x. knowsSpirit s \<and> represented s x \<and> \<not> knowsNature x) \<and> \<not> (\<forall> s x. knowsSpirit s \<longrightarrow> represented s x \<longrightarrow> knowsNature x)"
  using assms by blast

lemma grasping_a_nobler_object_in_a_confused_way_cannot_establish_distinct_knowledge_of_every_lesser_object:
  fixes angel plant :: "'object"
    and rank :: "'object \<Rightarrow> nat"
    and broadly clearly :: "'object \<Rightarrow> bool"
  assumes "rank plant < rank angel"
    "broadly angel"
    "\<not> clearly plant"
  shows "(broadly angel \<and> \<not> clearly plant) \<and> \<not> (\<forall> x y. rank y < rank x \<longrightarrow> broadly x \<longrightarrow> clearly y)"
  using assms by blast

lemma learning_during_a_long_life_excludes_prior_omniscience_in_the_domain_to_which_the_learned_fact_belongs:
  fixes demon :: "'spirit"
    and event :: "'fact"
    and experienced laterKnows :: "'spirit \<Rightarrow> 'fact \<Rightarrow> bool"
    and goodWill :: "'spirit \<Rightarrow> bool"
    and priorKnows inDomain :: "'fact \<Rightarrow> bool"
  assumes "experienced demon event"
    "\<forall> s f. experienced s f \<longrightarrow> laterKnows s f"
    "\<not> goodWill demon"
    "\<not> priorKnows event"
  shows "laterKnows demon event \<and> (inDomain event \<longrightarrow> \<not> (\<forall> e. inDomain e \<longrightarrow> priorKnows e))"
  proof -
  have learned: "laterKnows demon event \<and> \<not> (\<forall>s. laterKnows s event \<longrightarrow> goodWill s)" using empirical_knowledge_can_survive_the_loss_of_a_good_will[where fallen=demon and event=event and experienced=experienced and knows=laterKnows and goodWill=goodWill, OF assms(1-3)] .
  show ?thesis using learned assms(4) by blast
qed

lemma the_objection_from_wasted_study_requires_the_same_kind_of_knowledge_to_be_available_without_study:
  fixes difference :: "'question"
    and general studied yields :: "'question \<Rightarrow> bool"
    and futile :: "bool"
  assumes "studied difference \<and> \<not> general difference"
    "\<forall> x. studied x \<longrightarrow> \<not> general x \<longrightarrow> yields x"
    "futile \<longrightarrow> (\<forall> x. \<not> yields x)"
  shows "(\<exists> x. studied x \<and> \<not> general x \<and> yields x) \<and> \<not> futile"
  using assms by blast

lemma all_natural_kinds_can_fall_under_general_knowledge_without_all_their_specific_differences_being_known:
  fixes natural represented inGeneral distinctly :: "'object \<Rightarrow> bool"
    and oak :: "'object"
  assumes "\<forall> x. natural x \<longrightarrow> represented x"
    "\<forall> x. represented x \<longrightarrow> inGeneral x"
    "natural oak"
    "\<not> distinctly oak"
  shows "(\<forall> x. natural x \<longrightarrow> inGeneral x) \<and> \<not> (\<forall> x. natural x \<longrightarrow> distinctly x) \<and> (\<exists> x. natural x \<and> inGeneral x \<and> \<not> distinctly x)"
  proof -
  have r: "(\<forall>x. natural x \<longrightarrow> inGeneral x) \<and> (\<exists>x. natural x \<and> \<not> distinctly x)" using general_knowledge_of_natures_can_lack_specific_distinctness[where natural=natural and coveredByLikeness=represented and broadlyKnown=inGeneral and distinctlyKnown=distinctly and kind=oak, OF assms] .
  show ?thesis using r by blast
qed

lemma augustines_firmament_is_made_known_to_the_intellectual_creature_in_an_order_distinct_from_its_own_creation:
  fixes light firmament :: "'item"
    and known created :: "'item \<Rightarrow> nat"
  assumes "known light = created light"
    "known firmament < created firmament"
  shows "light \<noteq> firmament \<and> known firmament < created firmament \<and> \<not> (\<forall> x. known x < created x)"
  using augustines_intellectual_light_knows_its_own_formation_in_being_formed_while_receiving_knowledge_of_lower_works_in_a_prior_order[where light=light and firmament=firmament and knowledgeOrder=known and naturalOrder=created, OF assms] assms(2) by blast

lemma knowing_an_angel_by_a_likeness_need_not_reproduce_the_species_by_which_the_angel_knows_a_natural_thing:
  fixes first second :: "'knower"
    and knowsAngel hasSpecies knowsBySpecies :: "'knower \<Rightarrow> bool"
  assumes "knowsAngel first \<and> knowsAngel second"
    "hasSpecies first \<and> \<not> hasSpecies second"
    "\<forall> k. knowsBySpecies k \<longleftrightarrow> hasSpecies k"
  shows "(knowsBySpecies first \<and> \<not> knowsBySpecies second) \<and> \<not> (\<forall> k. knowsAngel k \<longrightarrow> knowsBySpecies k)"
  using assms by blast

lemma the_same_qualification_can_apply_to_both_the_more_intelligible_object_and_the_natural_object:
  fixes angel plant :: "'object"
    and general clear :: "'object \<Rightarrow> bool"
  assumes "general angel \<and> \<not> clear angel"
    "general plant \<and> \<not> clear plant"
  shows "(general angel \<and> general plant) \<and> \<not> (general angel \<longrightarrow> clear plant) \<and> \<not> (\<forall> x. general x \<longrightarrow> clear x)"
  using assms by blast

lemma knowledge_of_present_natures_and_knowledge_of_contingent_events_requiring_a_cause_or_a_disclosure_have_different_domains:
  fixes future :: "'event"
    and known byCause disclosed :: "'event \<Rightarrow> bool"
  assumes "\<forall> e. known e \<longrightarrow> byCause e \<or> disclosed e"
    "\<not> byCause future"
    "\<not> disclosed future"
  shows "\<not> known future \<and> \<not> (\<forall> e. known e)"
  using assms by blast

lemma a_distinction_learned_by_study_can_be_a_real_increment_even_if_a_general_answer_is_already_available:
  fixes first second :: "'object"
    and general studied :: "'object \<Rightarrow> 'mark"
  assumes "general first = general second"
    "studied first \<noteq> studied second"
  shows "first \<noteq> second \<and> \<not> (\<exists> f. \<forall> x. f (general x) = studied x)"
  using assms by metis

end
