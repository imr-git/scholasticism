theory Aquinas_TheRangeOfProvidenceAndTheEffectsOfSecondaryCauses
  imports Aquinas_TheNecessityOfAConditionalAndTheVariationOfItsCauses
begin

lemma a_list_containing_the_heavens_elements_living_things_and_human_actions_still_requires_an_exhaustion_premise_to_cover_every_effect:
  fixes firstCreation :: "'effect"
    and listed mediated :: "'effect \<Rightarrow> bool"
  assumes "\<forall> x. listed x \<longrightarrow> mediated x"
    "\<not> mediated firstCreation"
  shows "\<not> listed firstCreation \<and> \<not> (\<forall> x. listed x) \<and> \<not> (\<forall> x. mediated x)"
  using assms by blast

lemma dependence_of_every_effect_on_the_divine_will_implies_universal_fate_only_if_every_such_effect_is_mediated:
  fixes creation :: "'effect"
    and willed throughMeans fated :: "'effect \<Rightarrow> bool"
  assumes "\<forall> x. willed x"
    "\<not> throughMeans creation"
    "\<forall> x. fated x \<longrightarrow> throughMeans x"
  shows "(willed creation \<and> \<not> fated creation) \<and> \<not> (\<forall> x. willed x \<longrightarrow> fated x)"
  using assms by blast

lemma a_disposition_in_movable_subjects_does_not_require_that_every_movable_subject_receive_it:
  fixes subject :: "'creature"
    and mutable underThisOrder :: "'creature \<Rightarrow> bool"
  assumes "\<forall> x. underThisOrder x \<longrightarrow> mutable x"
    "mutable subject"
    "\<not> underThisOrder subject"
  shows "(\<exists> x. mutable x \<and> \<not> underThisOrder x) \<and> \<not> (\<forall> x. mutable x \<longleftrightarrow> underThisOrder x) \<and> (\<forall> x. underThisOrder x \<longrightarrow> mutable x)"
  using assms by blast

lemma a_provided_effect_outside_the_fatal_series_makes_that_series_a_proper_part_of_the_provided_order:
  fixes exception :: "'effect"
    and provided fated :: "'effect \<Rightarrow> bool"
  assumes "\<forall> x. fated x \<longrightarrow> provided x"
    "provided exception \<and> \<not> fated exception"
  shows "(\<forall> x. fated x \<longrightarrow> provided x) \<and> (\<exists> x. provided x \<and> \<not> fated x) \<and> \<not> (\<forall> x. provided x \<longrightarrow> fated x)"
  using assms by blast

lemma initial_creation_and_the_glorification_of_a_spiritual_creature_supply_two_instances_of_direct_provision_outside_the_created_series:
  fixes creation glory :: "'effect"
    and immediate throughCreated fated provided :: "'effect \<Rightarrow> bool"
  assumes "immediate creation \<and> immediate glory"
    "\<forall> x. immediate x \<longrightarrow> \<not> throughCreated x"
    "\<forall> x. fated x \<longrightarrow> throughCreated x"
    "\<forall> x. immediate x \<longrightarrow> provided x"
  shows "(provided creation \<and> \<not> fated creation) \<and> (provided glory \<and> \<not> fated glory) \<and> \<not> (\<forall> x. provided x \<longrightarrow> fated x)"
  using immediate_divine_production_lies_outside_the_series_of_created_causes[where creation=creation and immediatelyProduced=immediate and throughCreatedCause=throughCreated and underFate=fated] immediate_divine_production_lies_outside_the_series_of_created_causes[where creation=glory and immediatelyProduced=immediate and throughCreatedCause=throughCreated and underFate=fated] assms by blast

lemma an_additional_required_intermediate_makes_a_course_depend_on_a_condition_absent_from_the_shorter_course:
  fixes near far :: "'route"
    and extra :: "'means"
    and required :: "'route \<Rightarrow> 'means \<Rightarrow> bool"
    and available :: "'means \<Rightarrow> bool"
    and completed :: "'route \<Rightarrow> bool"
  assumes "required far extra \<and> \<not> required near extra"
    "\<not> available extra"
    "\<forall> r m. completed r \<longrightarrow> required r m \<longrightarrow> available m"
  shows "\<not> completed far \<and> far \<noteq> near \<and> \<not> (\<forall> r s m. required r m \<longrightarrow> required s m)"
  using assms by metis

lemma omitting_the_words_about_stability_in_the_boethian_citation_leaves_the_argument_from_immediate_production_available:
  fixes glory :: "'effect"
    and immediate mediated fated stable :: "'effect \<Rightarrow> bool"
  assumes "immediate glory"
    "\<forall> e. immediate e \<longrightarrow> \<not> mediated e"
    "\<forall> e. fated e \<longrightarrow> mediated e"
  shows "\<not> fated glory \<and> ((stable glory \<longrightarrow> \<not> fated glory) \<and> (\<not> stable glory \<longrightarrow> \<not> fated glory))"
  using immediate_divine_production_lies_outside_the_series_of_created_causes[where creation=glory and immediatelyProduced=immediate and throughCreatedCause=mediated and underFate=fated, OF assms] by blast

lemma mediation_of_each_work_in_the_poetic_enumeration_suffices_to_place_each_listed_work_in_the_series:
  fixes creation :: "'work"
    and listed mediated fated :: "'work \<Rightarrow> bool"
  assumes "\<forall> w. listed w \<longrightarrow> mediated w"
    "\<forall> w. mediated w \<longleftrightarrow> fated w"
    "\<not> mediated creation"
  shows "(\<forall> w. listed w \<longrightarrow> fated w) \<and> \<not> listed creation \<and> \<not> fated creation"
  using assms by blast

lemma a_first_principle_with_an_immediate_effect_operates_beyond_what_depends_on_it_through_a_secondary_cause:
  fixes direct ordinary :: "'effect"
    and subjectToWill subjectToSeries :: "'effect \<Rightarrow> bool"
  assumes "\<forall> x. subjectToSeries x \<longrightarrow> subjectToWill x"
    "subjectToSeries ordinary"
    "subjectToWill direct \<and> \<not> subjectToSeries direct"
  shows "(subjectToWill ordinary \<and> subjectToWill direct \<and> ordinary \<noteq> direct) \<and> \<not> (\<forall> x. subjectToWill x \<longrightarrow> subjectToSeries x)"
  using assms by metis

lemma the_mutability_of_a_created_recipient_does_not_imply_that_a_mutable_agent_produced_it:
  fixes recipient :: "'creature"
    and mutableOf mediated :: "'creature \<Rightarrow> bool"
    and fromMutable :: "'creature \<Rightarrow> 'creature \<Rightarrow> bool"
  assumes "mutableOf recipient"
    "\<forall> a. \<not> fromMutable recipient a"
    "\<forall> x. mediated x \<longrightarrow> (\<exists> a. fromMutable x a)"
  shows "(mutableOf recipient \<and> \<not> mediated recipient) \<and> \<not> (\<forall> x. mutableOf x \<longrightarrow> mediated x)"
  using assms by blast

end
