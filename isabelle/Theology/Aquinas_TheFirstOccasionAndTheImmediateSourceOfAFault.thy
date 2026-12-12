theory Aquinas_TheFirstOccasionAndTheImmediateSourceOfAFault
  imports Aquinas_WhatAProbeRevealsAndToWhom A_Common_Origin_And_A_Particular_Suggestion
begin

lemma attributing_the_invention_of_impurity_to_an_agent_does_not_identify_the_instigator_of_every_subsequent_act:
  fixes instanceOf :: "'act \<Rightarrow> 'vice"
    and devised :: "'vice \<Rightarrow> bool"
    and prompted :: "'act \<Rightarrow> bool"
    and later :: "'act"
  assumes "\<forall> v. devised v"
    "\<not> prompted later"
  shows "(devised (instanceOf later) \<and> \<not> prompted later) \<and> \<not> (\<forall> x. devised (instanceOf x) \<longrightarrow> prompted x)"
  using assms by blast

lemma the_inference_from_the_title_child_to_a_present_suggestion_depends_on_taking_the_title_as_a_causal_description:
  fixes imitator :: "'person"
    and imitates calledChild prompted :: "'person \<Rightarrow> bool"
  assumes "imitates imitator \<and> \<not> prompted imitator"
    "\<forall> p. imitates p \<longrightarrow> calledChild p"
  shows "(calledChild imitator \<and> \<not> prompted imitator) \<and> \<not> (\<forall> p. calledChild p \<longrightarrow> prompted p)"
  using assms by blast

lemma the_necessity_of_help_for_every_meritorious_act_leaves_open_an_unassisted_failure_in_an_agent_assigned_a_guardian:
  fixes failure :: "'act"
    and earns helped sins urged :: "'act \<Rightarrow> bool"
  assumes "\<forall> x. earns x \<longrightarrow> helped x"
    "sins failure \<and> \<not> urged failure"
  shows "(\<forall> x. earns x \<longrightarrow> helped x) \<and> (\<exists> x. sins x \<and> \<not> urged x) \<and> \<not> (\<forall> x. sins x \<longrightarrow> urged x)"
  using assms by blast

lemma one_wrong_thought_arising_from_choice_suffices_to_refute_a_universal_about_the_personal_source_of_every_wrong_thought:
  fixes thought :: "'thought"
    and bad personal suggested good aided :: "'thought \<Rightarrow> bool"
  assumes "bad thought \<and> personal thought \<and> \<not> suggested thought"
    "\<forall> x. good x \<longrightarrow> aided x"
  shows "(\<exists> t. bad t \<and> personal t \<and> \<not> suggested t) \<and> \<not> (\<forall> t. bad t \<longrightarrow> suggested t)"
  using gennadiuss_case_of_a_wrong_thought_arising_from_ones_own_choice_excludes_universal_individual_demonic_instigation[where thought=thought and bad=bad and personal=personal and suggested=suggested and good=good and divineAid=aided, OF assms] by blast

lemma drying_the_wood_can_prepare_its_burning_without_being_the_act_that_sets_it_alight:
  fixes dryer lighter :: "'agent"
    and wood :: "'material"
    and dries prepares ignites :: "'agent \<Rightarrow> 'material \<Rightarrow> bool"
    and burns :: "'material \<Rightarrow> bool"
  assumes "dries dryer wood \<and> \<not> ignites dryer wood"
    "\<forall> x m. dries x m \<longrightarrow> prepares x m"
    "ignites lighter wood"
    "\<forall> x y m. prepares x m \<longrightarrow> ignites y m \<longrightarrow> burns m"
  shows "(prepares dryer wood \<and> burns wood \<and> dryer \<noteq> lighter) \<and> \<not> (\<forall> x m. prepares x m \<longrightarrow> ignites x m)"
  using assms by metis

lemma a_new_suggestion_is_unnecessary_for_excess_even_though_the_appetite_is_shared_with_a_well_governed_act:
  fixes moderate excess :: "'act"
    and hungry governed disorder urged :: "'act \<Rightarrow> bool"
  assumes "hungry moderate \<and> hungry excess"
    "governed moderate \<and> \<not> governed excess"
    "\<forall> x. disorder x \<longleftrightarrow> \<not> governed x"
    "\<not> urged excess"
  shows "(hungry moderate \<and> \<not> disorder moderate) \<and> (hungry excess \<and> disorder excess \<and> \<not> urged excess) \<and> moderate \<noteq> excess"
  using an_appetite_for_food_that_can_be_governed_or_exceed_its_measure_explains_how_a_particular_fault_can_arise_without_a_new_suggestion[where measured=moderate and excess=excess and hunger=hungry and followsRule=governed and disordered=disorder and prompted=urged, OF assms] assms(2) by metis

lemma the_universal_about_an_inherited_proneness_survives_the_counterexample_to_universal_individual_instigation:
  fixes caseOfFailure :: "'act"
    and fault common urged :: "'act \<Rightarrow> bool"
  assumes "fault caseOfFailure \<and> \<not> urged caseOfFailure"
    "\<forall> x. fault x \<longrightarrow> common x"
  shows "(\<forall> x. fault x \<longrightarrow> common x) \<and> (common caseOfFailure \<and> \<not> urged caseOfFailure) \<and> \<not> (\<forall> x. common x \<longrightarrow> urged x)"
  using a_cause_of_the_common_proneness_can_be_related_to_every_fault_through_that_origin_without_giving_each_fault_its_own_suggestion[where occasion=caseOfFailure and fault=fault and commonOrigin=common and particularSuggestion=urged, OF assms] assms(2) by blast

lemma descent_from_abraham_and_imitation_of_a_different_agent_can_be_predicated_of_the_same_person_under_different_respects:
  fixes speaker :: "'person"
    and ofAbraham followsOpponent calledChild urged :: "'person \<Rightarrow> bool"
  assumes "ofAbraham speaker"
    "followsOpponent speaker \<and> \<not> urged speaker"
    "\<forall> p. followsOpponent p \<longrightarrow> calledChild p"
  shows "(ofAbraham speaker \<and> calledChild speaker \<and> \<not> urged speaker) \<and> \<not> (\<forall> p. ofAbraham p \<longrightarrow> \<not> calledChild p)"
  using assms by blast

lemma a_prompted_instance_of_each_kind_of_fault_and_an_unprompted_instance_of_one_kind_are_compatible:
  fixes own :: "'act"
    and kind :: "'act \<Rightarrow> 'kind"
    and fault urged :: "'act \<Rightarrow> bool"
  assumes "fault own \<and> \<not> urged own"
    "\<forall> k. \<exists> x. fault x \<and> kind x = k \<and> urged x"
  shows "(\<exists> x. fault x \<and> kind x = kind own \<and> urged x \<and> x \<noteq> own) \<and> \<not> (\<forall> x. fault x \<longrightarrow> urged x)"
  using assms by metis

end
