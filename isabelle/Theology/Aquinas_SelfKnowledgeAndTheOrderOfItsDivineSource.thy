theory Aquinas_SelfKnowledgeAndTheOrderOfItsDivineSource
  imports Aquinas_UniversalityOfTheObjectAndOfTheMeansOfKnowing
begin

lemma ignorance_of_one_own_power_would_exclude_knowledge_of_essence_if_that_knowledge_disclosed_every_power:
  fixes witness :: "'kind"
    and own known :: "'kind \<Rightarrow> bool"
    and knowsEssence :: "bool"
  assumes "own witness"
    "\<not> known witness"
    "knowsEssence \<longrightarrow> (\<forall> f. own f \<longrightarrow> known f)"
  shows "\<not> knowsEssence \<and> \<not> (\<forall> f. own f \<longrightarrow> known f)"
  using assms by blast

lemma excluding_all_singulars_from_intellection_would_make_an_acting_pure_intellect_unable_to_know_itself:
  fixes angel :: "'person"
    and acts singular intelligible knownByAngel :: "'person \<Rightarrow> bool"
  assumes "acts angel"
    "\<forall> x. acts x \<longrightarrow> singular x"
    "\<forall> x. singular x \<longrightarrow> \<not> intelligible x"
    "\<forall> x. knownByAngel x \<longrightarrow> intelligible x"
  shows "singular angel \<and> \<not> knownByAngel angel"
  using assms by blast

lemma a_general_prohibition_on_being_moved_by_oneself_excludes_self_knowledge_only_if_knowing_requires_such_movement:
  fixes knows movedBy :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x y. knows x y \<longrightarrow> movedBy x y"
    "\<forall> x. \<not> movedBy x x"
  shows "(\<forall> x. \<not> knows x x) \<and> \<not> (\<exists> x. knows x x)"
  using assms by blast

lemma the_heavenly_lights_knowledge_at_its_formation_does_not_require_an_earlier_created_self_to_inform_it:
  fixes light firmament :: "'kind"
    and knowledgeOrder naturalOrder :: "'kind \<Rightarrow> nat"
  assumes "knowledgeOrder light = naturalOrder light"
    "knowledgeOrder firmament < naturalOrder firmament"
  shows "(light \<noteq> firmament \<and> \<not> (naturalOrder light < knowledgeOrder light)) \<and> \<not> (\<forall> x. knowledgeOrder x < naturalOrder x)"
  using augustines_intellectual_light_knows_its_own_formation_in_being_formed_while_receiving_knowledge_of_lower_works_in_a_prior_order[where light=light and firmament=firmament and knowledgeOrder=knowledgeOrder and naturalOrder=naturalOrder] assms by auto

lemma the_separation_of_builder_and_building_does_not_require_the_separation_of_sensory_power_and_the_form_of_what_it_sees:
  fixes building vision :: "'kind"
    and transitive immanent operation :: "'kind \<Rightarrow> bool"
    and externalTerm internalForm :: "'kind \<Rightarrow> bool"
  assumes "transitive building \<and> externalTerm building"
    "operation vision \<and> internalForm vision \<and> immanent vision"
    "\<forall> k. immanent k \<longrightarrow> \<not> externalTerm k"
  shows "(externalTerm building \<and> \<not> externalTerm vision) \<and> building \<noteq> vision \<and> \<not> (\<forall> k. operation k \<longrightarrow> externalTerm k)"
  using assms by metis

lemma constant_possession_of_a_form_excludes_an_acquisition_of_it_from_a_state_of_privation:
  fixes now :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and hasForm knows :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. hasForm t"
    "\<forall> t. hasForm t \<longrightarrow> knows t"
  shows "knows now \<and> \<not> (\<exists> t. prior t now \<and> \<not> hasForm t)"
  using assms by blast

lemma the_hypothesis_of_subsistent_heat_tests_whether_inherence_is_necessary_for_formal_efficacy:
  fixes fire imagined :: "'kind"
    and hot inheres heats :: "'kind \<Rightarrow> bool"
  assumes "hot fire \<and> inheres fire"
    "\<forall> x. hot x \<longrightarrow> heats x"
  shows "(hot imagined \<and> \<not> inheres imagined) \<longrightarrow> (heats fire \<and> heats imagined) \<and> \<not> (\<forall> x. heats x \<longrightarrow> inheres x)"
  using assms by blast

lemma an_angels_intelligible_and_present_substantial_form_can_be_the_principle_of_its_self_knowledge_without_a_prior_impression:
  fixes angel :: "'person"
    and ownForm :: "'person \<Rightarrow> 'kind"
    and intelligible present knowsThrough :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and lackedBefore :: "'kind \<Rightarrow> bool"
  assumes "intelligible (ownForm angel) angel"
    "present (ownForm angel) angel"
    "\<forall> f x. intelligible f x \<longrightarrow> present f x \<longrightarrow> knowsThrough f x"
    "\<not> lackedBefore (ownForm angel)"
  shows "knowsThrough (ownForm angel) angel \<and> \<not> (\<forall> f. knowsThrough f angel \<longrightarrow> lackedBefore f)"
  using an_immaterial_subsistent_form_knows_itself[where angel=angel and ownForm=ownForm and actuallyIntelligible=intelligible and presentIn=present and knowsThrough=knowsThrough] assms by blast

lemma the_affirmative_reading_of_the_angels_knowledge_removes_the_premise_of_ignorance_without_transferring_exhaustive_knowledge_of_the_orders:
  fixes angel god :: "'person"
    and power hierarchy :: "'kind"
    and knows exactlyKnows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knows angel power"
    "exactlyKnows god hierarchy"
    "\<forall> x. exactlyKnows x hierarchy \<longrightarrow> x = god"
    "angel \<noteq> god"
  shows "(knows angel power \<and> \<not> exactlyKnows angel hierarchy) \<and> \<not> (\<not> knows angel power) \<and> exactlyKnows god hierarchy"
  using assms by blast

lemma knowing_ones_power_can_coexist_with_not_comprehending_its_entire_order_of_procession_from_divine_wisdom:
  fixes angelicPower :: "'kind"
    and understands completelyExplains :: "'kind \<Rightarrow> bool"
    and comprehendsWisdom :: "bool"
  assumes "understands angelicPower"
    "\<forall> f. completelyExplains f \<longrightarrow> comprehendsWisdom"
    "\<not> comprehendsWisdom"
  shows "(understands angelicPower \<and> \<not> completelyExplains angelicPower) \<and> \<not> (\<forall> f. understands f \<longrightarrow> completelyExplains f)"
  using assms by blast

lemma a_singular_without_individuating_matter_is_a_counterexample_to_excluding_all_singulars_from_actual_intelligibility:
  fixes angel :: "'person"
    and singular individuatedByMatter subsistingForm intelligible :: "'person \<Rightarrow> bool"
  assumes "singular angel"
    "subsistingForm angel \<and> \<not> individuatedByMatter angel"
    "\<forall> x. subsistingForm x \<longrightarrow> \<not> individuatedByMatter x \<longrightarrow> intelligible x"
  shows "(singular angel \<and> intelligible angel) \<and> \<not> (\<forall> x. singular x \<longrightarrow> \<not> intelligible x)"
  using assms by blast

lemma the_rule_for_receiving_an_absent_form_does_not_make_antecedent_motion_necessary_for_self_intellection:
  fixes now :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and hasForm knows transitive :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. hasForm t"
    "\<forall> t. hasForm t \<longrightarrow> knows t"
    "\<not> transitive now"
  shows "(knows now \<and> \<not> transitive now) \<and> \<not> (\<exists> t. prior t now \<and> \<not> hasForm t)"
  using constant_possession_of_a_form_excludes_an_acquisition_of_it_from_a_state_of_privation[where now=now and prior=prior and hasForm=hasForm and knows=knows] assms by blast

end
