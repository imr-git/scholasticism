theory Aquinas_StatementsTensesAndPracticalKnowledge
  imports Aquinas_ThePresenceOfContingentEvents
begin

lemma a_compositional_requirement_on_the_knower_would_exclude_divine_knowledge_of_statements:
  fixes god :: "'kind"
    and knowsStatements formsCompositions :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. knowsStatements x \<longrightarrow> formsCompositions x"
    "\<not> formsCompositions god"
  shows "\<not> knowsStatements god"
  using assms by auto

lemma the_objection_requires_a_representing_form_to_reproduce_the_composition_of_a_statement:
  fixes god :: "'kind"
    and knowsStatements hasRepresentingForm hasCompositeForm :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. knowsStatements x \<longrightarrow> hasRepresentingForm x"
    "\<forall> x. hasRepresentingForm x \<longrightarrow> hasCompositeForm x"
    "\<not> hasCompositeForm god"
  shows "\<not> knowsStatements god"
  using assms by auto

lemma the_psalmists_claim_about_human_thoughts_reaches_the_propositional_contents_they_include:
  fixes thought :: "'person"
    and propositionContent :: "'kind"
    and isHumanThought knownThought :: "'person \<Rightarrow> bool"
    and contains :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and knownContent :: "'kind \<Rightarrow> bool"
  assumes "isHumanThought thought \<and> contains thought propositionContent"
    "\<forall> t. isHumanThought t \<longrightarrow> knownThought t"
    "\<forall> t p. knownThought t \<longrightarrow> contains t p \<longrightarrow> knownContent p"
  shows "knownContent propositionContent"
  using assms by auto

lemma knowledge_of_created_powers_reaches_a_statement_even_before_a_human_has_formed_it:
  fixes p :: "'kind"
    and possibleStatement :: "'kind \<Rightarrow> bool"
    and canForm :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and inPower known uttered :: "'kind \<Rightarrow> bool"
  assumes "\<forall> q. possibleStatement q \<longrightarrow> (\<exists> x. canForm x q)"
    "\<forall> x q. canForm x q \<longrightarrow> inPower q"
    "\<forall> q. inPower q \<longrightarrow> known q"
    "possibleStatement p \<and> \<not> uttered p"
  shows "known p \<and> \<not> uttered p"
  using knowledge_of_all_formable_propositions[where possibleStatement=possibleStatement and canForm=canForm and inCreaturePower=inPower and known=known, OF assms(1,2,3), rule_format, of p] assms(4) by blast

lemma the_need_to_recombine_separately_grasped_concepts_belongs_to_a_limited_representation:
  fixes human god :: "'person"
    and fact :: "'kind"
    and sufficientFor knowsImmediately :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> sufficientFor human fact"
    "sufficientFor god fact"
    "\<forall> x p. sufficientFor x p \<longrightarrow> knowsImmediately x p"
  shows "knowsImmediately god fact \<and> \<not> sufficientFor human fact"
  using assms by auto

lemma knowledge_of_composed_content_is_excluded_only_if_it_must_have_a_composed_mode:
  fixes propositionContent :: "'kind"
    and known knownCompositionally :: "'kind \<Rightarrow> bool"
  assumes "known propositionContent"
    "\<not> knownCompositionally propositionContent"
  shows "\<not> (\<forall> p. known p \<longrightarrow> knownCompositionally p)"
  using assms by auto

lemma representation_of_the_reality_signified_can_reach_a_statement_without_copying_its_syntax:
  fixes statement :: "'kind"
    and fact :: "'person"
    and signifies :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and represented :: "'person \<Rightarrow> bool"
    and knownContent :: "'kind \<Rightarrow> bool"
  assumes "signifies statement fact"
    "represented fact"
    "\<forall> p x. signifies p x \<longrightarrow> represented x \<longrightarrow> knownContent p"
  shows "\<exists> x. signifies statement x \<and> represented x \<and> knownContent statement"
  using assms by auto

lemma the_objection_applies_the_rule_for_temporal_relative_titles_to_divine_knowledge:
  fixes knowledge :: "'kind"
    and refersToChangingObject changesInItself :: "'kind \<Rightarrow> bool"
  assumes "refersToChangingObject knowledge"
    "\<forall> x. refersToChangingObject x \<longrightarrow> changesInItself x"
  shows "\<exists> x. refersToChangingObject x \<and> changesInItself x"
  using assms by auto

lemma the_inference_from_unproduced_possibles_to_new_knowledge_requires_ignorance_of_the_unproduced:
  fixes candidate :: "'kind"
    and producible produced knowable known :: "'kind \<Rightarrow> bool"
  assumes "producible candidate \<and> \<not> produced candidate"
    "\<forall> x. producible x \<longrightarrow> knowable x"
    "\<forall> x. known x \<longrightarrow> produced x"
  shows "\<exists> x. knowable x \<and> \<not> known x"
  using assms by auto

lemma factivity_makes_a_future_tensed_claim_about_the_nativity_cease_to_be_currently_known_as_true:
  fixes before after :: "'kind"
    and futureBirth knownAsFuture :: "'kind \<Rightarrow> bool"
  assumes "knownAsFuture before \<and> \<not> futureBirth after"
    "\<forall> t. knownAsFuture t \<longrightarrow> futureBirth t"
  shows "knownAsFuture before \<and> \<not> knownAsFuture after"
  using assms by auto

lemma the_unchangeableness_of_the_giver_in_james_excludes_a_change_in_a_knowledge_identical_to_him:
  fixes giver knowledge :: "'kind"
    and varies :: "'kind \<Rightarrow> bool"
  assumes "\<not> varies giver"
    "knowledge = giver"
  shows "\<not> varies knowledge"
  using immutability_of_divine_knowledge[where knowledge=knowledge and essence=giver and varies=varies, OF assms(2,1)] .

lemma the_identity_of_divine_intellection_with_substance_transfers_invariability_to_knowledge:
  fixes knowledge substance :: "'kind"
    and potentialTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and varies :: "'kind \<Rightarrow> bool"
  assumes "knowledge \<noteq> substance \<longrightarrow> potentialTo substance knowledge"
    "\<forall> f. \<not> potentialTo substance f"
    "\<not> varies substance"
  shows "knowledge = substance \<and> \<not> varies knowledge"
  proof -
  have h: "knowledge = substance" using the_divine_act_of_understanding_is_substance[where intellectAct=knowledge and substance=substance and potentialTo=potentialTo, OF assms(1,2)] .
  show ?thesis using h immutability_of_divine_knowledge[where knowledge=knowledge and essence=substance and varies=varies, OF h assms(3)] by blast
qed

lemma change_of_an_exterior_correlative_does_not_force_change_in_an_immanent_act_or_representation:
  fixes before after :: "'person"
    and exteriorRelation :: "'person \<Rightarrow> bool"
    and intelligiblePresence :: "'person \<Rightarrow> 'kind"
  assumes "\<not> exteriorRelation before \<and> exteriorRelation after"
    "intelligiblePresence before = intelligiblePresence after"
  shows "intelligiblePresence before = intelligiblePresence after \<and> \<not> (\<forall> s t. intelligiblePresence s = intelligiblePresence t \<longrightarrow> (exteriorRelation s \<longleftrightarrow> exteriorRelation t))"
  using assms by auto

lemma the_unmade_possible_is_already_known_and_need_not_become_a_new_item_of_knowledge:
  fixes possibleCase :: "'kind"
    and possible produced :: "'kind \<Rightarrow> bool"
    and knownAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "possible possibleCase \<and> \<not> produced possibleCase"
    "\<forall> t x. possible x \<longrightarrow> knownAt t x"
  shows "\<not> produced possibleCase \<and> \<not> (\<exists> s t. \<not> knownAt s possibleCase \<and> knownAt t possibleCase)"
  using assms by auto

lemma the_same_nativity_can_be_designated_by_tensed_expressions_whose_truth_conditions_differ:
  fixes futureWords pastWords :: "'kind"
    and birth :: "'person"
    and designates :: "'kind \<Rightarrow> 'person"
    and trueNow :: "'kind \<Rightarrow> bool"
  assumes "designates futureWords = birth \<and> designates pastWords = birth"
    "\<not> trueNow futureWords \<and> trueNow pastWords"
  shows "(futureWords \<noteq> pastWords \<and> designates futureWords = designates pastWords) \<and> \<not> (\<forall> p q. designates p = designates q \<longrightarrow> (trueNow p \<longleftrightarrow> trueNow q))"
  proof -
  have d: "futureWords \<noteq> pastWords" using assms(2) by auto
  have h: "futureWords \<noteq> pastWords \<and> designates futureWords = designates pastWords" using earlier_and_later_tense_descriptions_can_designate_the_same_known_event[where futureWords=futureWords and pastWords=pastWords and event=birth and designates=designates] assms(1) d by blast
  show ?thesis using h assms(2) by blast
qed

lemma a_tensed_statement_changes_truth_value_while_the_truth_about_each_date_stays_fixed:
  fixes sittingTime standingTime :: "'kind"
    and sits :: "'kind \<Rightarrow> bool"
    and judgedSeatedAt :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sits sittingTime \<and> \<not> sits standingTime"
    "\<forall> s t. judgedSeatedAt s t \<longleftrightarrow> sits t"
  shows "\<forall> s. judgedSeatedAt s sittingTime \<and> \<not> judgedSeatedAt s standingTime"
  using assms by auto

lemma the_objection_excludes_speculation_only_if_causality_applies_in_every_respect:
  fixes divineKnowing :: "'kind"
    and causesItsObject speculative :: "'kind \<Rightarrow> bool"
  assumes "causesItsObject divineKnowing"
    "\<forall> k. speculative k \<longrightarrow> \<not> causesItsObject k"
  shows "\<not> speculative divineKnowing"
  using assms by auto

lemma the_objection_makes_abstraction_from_things_essential_to_speculation:
  fixes divineKnowing :: "'kind"
    and speculative acquiredFromThings :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. speculative k \<longrightarrow> acquiredFromThings k"
    "\<not> acquiredFromThings divineKnowing"
  shows "\<not> speculative divineKnowing"
  using assms by auto

lemma the_dignity_of_contemplation_supplies_an_argument_for_its_divine_attribution:
  fixes contemplation :: "'kind"
    and noblePerfection attributable possessedByGod :: "'kind \<Rightarrow> bool"
  assumes "noblePerfection contemplation"
    "\<forall> k. noblePerfection k \<longrightarrow> attributable k"
    "\<forall> k. attributable k \<longrightarrow> possessedByGod k"
  shows "possessedByGod contemplation"
  using assms by auto

lemma the_builders_house_can_be_speculative_by_mode_or_end_while_remaining_an_object_of_art:
  fixes analyst builder :: "'person"
    and house :: "'kind"
    and producible :: "'kind \<Rightarrow> bool"
    and studiesForTruth intendsConstruction :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and practicalByEnd :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "producible house"
    "studiesForTruth analyst house \<and> \<not> intendsConstruction analyst house \<and> intendsConstruction builder house"
    "\<forall> p x. practicalByEnd p x \<longleftrightarrow> intendsConstruction p x"
  shows "producible house \<and> studiesForTruth analyst house \<and> \<not> practicalByEnd analyst house \<and> practicalByEnd builder house"
  using assms by auto

lemma the_unproduced_possible_and_the_unproducible_divine_self_differ_as_objects_of_speculation:
  fixes god possibleWork actualWork :: "'kind"
    and producible produced practicalEnd purelySpeculative :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. practicalEnd x \<longleftrightarrow> produced x"
    "\<forall> x. \<not> producible x \<longrightarrow> purelySpeculative x"
    "\<forall> x. produced x \<longrightarrow> producible x"
    "\<not> producible god"
    "(producible possibleWork \<and> \<not> produced possibleWork) \<and> produced actualWork"
  shows "(purelySpeculative god \<and> \<not> practicalEnd god) \<and> \<not> practicalEnd possibleWork \<and> practicalEnd actualWork"
  using practical_knowledge_depends_on_a_productive_end[where producible=producible and produced=produced and practicalAsToEnd=practicalEnd and purelySpeculative=purelySpeculative, OF assms(1,2,3)] assms(1)[rule_format, of actualWork] assms(4,5) by blast

lemma practical_knowledge_of_a_disorder_can_ground_its_treatment_without_producing_it:
  fixes disease :: "'kind"
    and treated practicallyKnown producedByHealer :: "'kind \<Rightarrow> bool"
  assumes "treated disease \<and> \<not> producedByHealer disease"
    "\<forall> x. treated x \<longrightarrow> practicallyKnown x"
  shows "practicallyKnown disease \<and> \<not> (\<forall> x. practicallyKnown x \<longrightarrow> producedByHealer x)"
  using assms by auto

lemma actual_and_virtual_causality_do_not_make_god_a_product_of_his_knowledge:
  fixes god possibleWork actualWork :: "'kind"
    and producible produced :: "'kind \<Rightarrow> bool"
  assumes "\<not> producible god"
    "producible possibleWork \<and> \<not> produced possibleWork"
    "produced actualWork"
    "\<forall> x. produced x \<longrightarrow> producible x"
  shows "\<not> produced god \<and> (producible possibleWork \<and> \<not> produced possibleWork) \<and> producible actualWork"
  using assms by auto

lemma divine_speculation_gives_a_counterexample_to_abstraction_as_a_universal_definition:
  fixes selfKnowledge :: "'kind"
    and speculative acquiredFromThings :: "'kind \<Rightarrow> bool"
  assumes "speculative selfKnowledge \<and> \<not> acquiredFromThings selfKnowledge"
  shows "\<not> (\<forall> k. speculative k \<longrightarrow> acquiredFromThings k)"
  using assms by auto

lemma perfect_knowledge_of_a_producible_object_includes_how_it_can_be_made:
  fixes work :: "'kind"
    and producible perfectlyKnown speculativeAccount knowsHowToProduce :: "'kind \<Rightarrow> bool"
  assumes "producible work \<and> perfectlyKnown work"
    "\<forall> x. perfectlyKnown x \<longrightarrow> speculativeAccount x"
    "\<forall> x. perfectlyKnown x \<longrightarrow> producible x \<longrightarrow> knowsHowToProduce x"
  shows "speculativeAccount work \<and> knowsHowToProduce work"
  using assms by auto

end
