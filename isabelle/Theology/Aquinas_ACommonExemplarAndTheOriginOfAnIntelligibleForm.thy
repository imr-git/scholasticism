theory Aquinas_ACommonExemplarAndTheOriginOfAnIntelligibleForm
  imports Aquinas_TheFacultyOfKnowingAndTheFormThroughWhichItKnows Lombard_Knowledge_And_Authorship_Arguments
begin

lemma the_dilemma_of_exemplar_or_image_makes_a_cognitive_likeness_depend_on_the_object_only_if_the_two_causal_directions_are_exhaustive:
  fixes thing likeness :: "'kind"
    and resembles causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "resembles likeness thing"
    "\<forall> a b. resembles a b \<longrightarrow> causes a b \<or> causes b a"
    "\<not> causes likeness thing"
  shows "causes thing likeness \<and> \<not> (causes thing likeness \<longrightarrow> causes likeness thing)"
  using assms by blast

lemma greater_intellectual_light_entails_the_proposed_abstraction_only_under_a_transfer_across_two_different_inputs:
  fixes human angel :: "'person"
    and image thing :: "'kind"
    and strength :: "'person \<Rightarrow> nat"
    and canAbstract :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "canAbstract human image"
    "strength human < strength angel"
    "\<forall> x y f. strength x < strength y \<longrightarrow> canAbstract x f \<longrightarrow> canAbstract y f"
  shows "canAbstract angel image \<and> ((canAbstract angel image \<longrightarrow> canAbstract angel thing) \<longleftrightarrow> canAbstract angel thing)"
  using assms by blast

lemma equal_access_to_nearby_and_remote_objects_makes_a_journey_useless_only_if_its_entire_purpose_is_to_learn:
  fixes before after :: "'person"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and useful forLearning :: "bool"
  assumes "\<forall> x. knows before x \<longleftrightarrow> knows after x"
    "forLearning \<longrightarrow> (\<exists> x. knows after x \<and> \<not> knows before x)"
    "useful \<longrightarrow> forLearning"
  shows "\<not> forLearning \<and> \<not> useful"
  using assms by blast

lemma receiving_a_divine_truth_without_assembling_sensible_parts_refutes_a_universal_requirement_for_sensory_acquisition:
  fixes truth :: "'kind"
    and divine known gatheredFromSenses :: "'kind \<Rightarrow> bool"
  assumes "divine truth \<and> known truth"
    "\<forall> x. divine x \<longrightarrow> known x \<longrightarrow> \<not> gatheredFromSenses x"
  shows "(known truth \<and> \<not> gatheredFromSenses truth) \<and> \<not> (\<forall> x. known x \<longrightarrow> gatheredFromSenses x)"
  using assms by blast

lemma successive_reception_of_incompatible_forms_in_an_earthly_subject_and_the_possession_of_a_complete_range_give_two_patterns_of_perfection:
  fixes lower upper :: "'person"
    and pending :: "'kind"
    and possible realized :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "possible lower pending \<and> \<not> realized lower pending"
    "\<forall> f. possible upper f \<longrightarrow> realized upper f"
  shows "(\<exists> f. possible lower f \<and> \<not> realized lower f) \<and> \<not> (\<exists> f. possible upper f \<and> \<not> realized upper f) \<and> lower \<noteq> upper"
  using assms by metis

lemma when_natural_species_are_either_abstracted_or_connatural_the_absence_of_sense_excludes_the_acquired_origin:
  fixes angel :: "'person"
    and naturalForm abstracted connatural :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and needsSense :: "'person \<Rightarrow> bool"
    and form :: "'kind"
  assumes "\<forall> f. naturalForm f angel \<longrightarrow> abstracted f angel \<or> connatural f angel"
    "\<forall> f. abstracted f angel \<longrightarrow> needsSense angel"
    "\<not> needsSense angel"
    "naturalForm form angel"
  shows "(connatural form angel \<and> \<not> abstracted form angel) \<and> (\<forall> f. naturalForm f angel \<longrightarrow> connatural f angel)"
  using connatural_species_without_sensory_abstraction[where angel=angel and naturalForm=naturalForm and abstracted=abstracted and connatural=connatural and needsSense=needsSense] assms by blast

lemma augustines_intellectual_light_knows_its_own_formation_in_being_formed_while_receiving_knowledge_of_lower_works_in_a_prior_order:
  fixes light firmament :: "'kind"
    and knowledgeOrder naturalOrder :: "'kind \<Rightarrow> nat"
  assumes "knowledgeOrder light = naturalOrder light"
    "knowledgeOrder firmament < naturalOrder firmament"
  shows "light \<noteq> firmament \<and> \<not> (\<forall> x. knowledgeOrder x < naturalOrder x) \<and> \<not> (\<forall> x. knowledgeOrder x = naturalOrder x)"
  using assms by (metis less_irrefl_nat)

lemma two_distinct_effects_of_one_exemplar_supply_a_third_origin_for_a_likeness_besides_direct_causation_in_either_direction:
  fixes source species thing :: "'kind"
    and gives represents :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "gives source species \<and> gives source thing"
    "\<forall> x y. gives source x \<longrightarrow> gives source y \<longrightarrow> represents x y"
    "\<not> gives species thing \<and> \<not> gives thing species"
  shows "(represents species thing \<and> gives source species \<and> gives source thing) \<and> \<not> (\<forall> x y. represents x y \<longrightarrow> gives x y \<or> gives y x)"
  using assms by blast

lemma the_divine_knowledge_preceding_the_work_and_its_disclosure_to_the_intellectual_creature_have_different_bearers:
  fixes work :: "'kind"
    and planned divineKnowledge existsBefore disclosed angelicKnowledge :: "'kind \<Rightarrow> bool"
  assumes "planned work"
    "\<forall> x. planned x \<longrightarrow> divineKnowledge x"
    "\<forall> x. planned x \<longrightarrow> \<not> existsBefore x"
    "disclosed work"
    "\<forall> x. divineKnowledge x \<longrightarrow> disclosed x \<longrightarrow> angelicKnowledge x"
  shows "(divineKnowledge work \<and> angelicKnowledge work) \<and> \<not> existsBefore work"
  using a_created_thing_is_known_before_its_natural_existence[where work=work and aboutToMake=planned and knownBefore=divineKnowledge and existsBefore=existsBefore] assms by blast

lemma abstraction_through_the_intermediate_mode_of_an_image_requires_an_imaginative_capacity_and_even_possible_abstraction_does_not_show_its_use:
  fixes angel :: "'kind"
    and canAbstract imagines exercises needsForm :: "'kind \<Rightarrow> bool"
  assumes "\<forall> a. canAbstract a \<longrightarrow> imagines a"
    "\<not> imagines angel"
    "\<forall> a. exercises a \<longrightarrow> needsForm a"
    "\<not> needsForm angel"
  shows "(\<not> canAbstract angel \<and> \<not> exercises angel) \<and> (canAbstract angel \<longrightarrow> \<not> exercises angel)"
  using assms by blast

lemma a_change_of_place_for_action_can_leave_the_range_of_known_objects_unchanged:
  fixes angel :: "'person"
    and early late :: "'kind"
    and region :: "'kind \<Rightarrow> nat"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> nat"
    and moves :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and knows :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "acts angel early = region early"
    "acts angel late = region late"
    "region early \<noteq> region late"
    "\<forall> x u v. acts x u \<noteq> acts x v \<longrightarrow> moves x u v"
    "\<forall> n. knows early n \<longleftrightarrow> knows late n"
  shows "(moves angel early late \<and> early \<noteq> late) \<and> \<not> (\<exists> n. knows late n \<and> \<not> knows early n)"
  using a_change_of_the_unique_field_of_application_defines_motion_and_requires_two_distinct_stages[where angel=angel and early=early and late=late and region=region and acts=acts and moves=moves] assms by blast

end
