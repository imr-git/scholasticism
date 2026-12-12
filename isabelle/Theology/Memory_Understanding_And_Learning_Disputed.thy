theory Memory_Understanding_And_Learning_Disputed
  imports Acquisition_Loss_And_Senses_Of_Prudence_Disputed Prudence_Integral_Parts
begin

lemma the_argument_from_different_faculties_requires_each_integral_condition_to_inhere_in_the_same_faculty_as_the_whole:
  fixes seat :: "'h \<Rightarrow> 'f"
    and integralTo :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and memory prudence :: "'h"
  assumes "seat memory \<noteq> seat prudence"
    "\<forall> x y. integralTo x y \<longrightarrow> seat x = seat y"
  shows "\<not> integralTo memory prudence"
  using assms by blast

lemma the_objection_from_natural_memory_treats_natural_origin_as_excluding_cooperation_in_an_acquired_habit:
  fixes natural acquired :: "'h \<Rightarrow> bool"
    and integralTo :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and memory prudence :: "'h"
  assumes "natural memory"
    "acquired prudence"
    "\<forall> x y. natural x \<longrightarrow> acquired y \<longrightarrow> \<not> integralTo x y"
  shows "\<not> integralTo memory prudence"
  using assms by blast

lemma the_objection_from_past_and_future_requires_identity_of_the_times_represented_by_memory_and_by_counsel:
  fixes temporalObject :: "'h \<Rightarrow> 't"
    and requiredBy :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and memory prudence :: "'h"
    and past future :: "'t"
  assumes "temporalObject memory = past \<and> temporalObject prudence = future"
    "past \<noteq> future"
    "\<forall> x y. requiredBy x y \<longrightarrow> temporalObject x = temporalObject y"
  shows "\<not> requiredBy memory prudence"
  using assms by metis

lemma ciceros_rhetorical_division_counts_memory_among_the_conditions_belonging_to_prudence:
  fixes namedByCicero integralRequirement :: "'h \<Rightarrow> bool"
    and memory :: "'h"
  assumes "namedByCicero memory"
    "\<forall> h. namedByCicero h \<longrightarrow> integralRequirement h"
  shows "integralRequirement memory"
  using assms by blast

lemma an_earlier_remembered_particular_can_supply_a_case_needed_for_a_rational_application:
  fixes recognized due :: "'c \<Rightarrow> bool"
    and rememberedCase :: "'c"
  assumes "\<forall> c. recognized c \<longrightarrow> due c"
    "recognized rememberedCase"
  shows "due rememberedCase"
  using assms by (rule a_universal_rule_can_be_applied_when_a_particular_case_is_recognized)

primrec follow_cue :: "('a \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a" where
  "follow_cue f 0 a = a"
| "follow_cue f (Suc n) a = f (follow_cue f n a)"

lemma a_memorial_sequence_can_recover_a_later_item_by_ordered_recollection:
  "follow_cue f (m + n) a = follow_cue f n (follow_cue f m a)"
  by (induction n) simp_all

lemma past_evidence_and_a_future_decision_can_have_distinct_objects_while_the_former_supports_the_latter:
  fixes past future :: "'e \<Rightarrow> bool"
    and evidenceFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and earlier later :: "'e"
  assumes "past earlier \<and> future later"
    "\<forall> e. past e \<longrightarrow> \<not> future e"
    "evidenceFor earlier later"
  shows "\<exists> x y. x \<noteq> y \<and> past x \<and> future y \<and> evidenceFor x y"
  using assms by metis

lemma the_argument_from_the_division_of_intellectual_virtues_treats_every_use_of_understanding_as_the_same_habit:
  fixes coordinate integralTo :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and understanding prudence :: "'h"
  assumes "coordinate understanding prudence"
    "\<forall> x y. coordinate x y \<longrightarrow> \<not> integralTo x y"
  shows "\<not> integralTo understanding prudence"
  using assms by blast

lemma the_objection_from_the_gift_of_understanding_requires_its_correlation_with_faith_to_be_exclusive:
  fixes corresponds :: "'h \<Rightarrow> 'v \<Rightarrow> bool"
    and understanding :: "'h"
    and faith prudence :: "'v"
  assumes "corresponds understanding faith"
    "\<forall> x v w. corresponds x v \<longrightarrow> corresponds x w \<longrightarrow> v = w"
    "faith \<noteq> prudence"
  shows "\<not> corresponds understanding prudence"
  using assms by blast

lemma limiting_understanding_to_universals_would_exclude_the_particular_minor_premise:
  fixes singular graspedByUnderstanding :: "'o \<Rightarrow> bool"
    and minor :: "'o"
  assumes "singular minor"
    "\<forall> x. graspedByUnderstanding x \<longrightarrow> \<not> singular x"
  shows "\<not> graspedByUnderstanding minor"
  using assms by blast

lemma ciceros_intelligentia_and_macrobiuss_intellectus_can_designate_one_item_in_the_two_lists:
  fixes referent :: "'t \<Rightarrow> 'h"
    and listedByCicero listedByMacrobius :: "'h \<Rightarrow> bool"
    and intelligentia intellectus :: "'t"
  assumes "listedByCicero (referent intelligentia)"
    "listedByMacrobius (referent intellectus)"
    "referent intelligentia = referent intellectus"
  shows "\<exists> h. listedByCicero h \<and> listedByMacrobius h"
  using assms by metis

lemma the_rule_against_doing_wrong_can_reach_the_singular_action_only_with_a_singular_minor:
  fixes wrongful permissible :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<forall> a. wrongful a \<longrightarrow> \<not> permissible a"
    "wrongful act"
  shows "\<not> permissible act"
  by (rule a_universal_rule_can_be_applied_when_a_particular_case_is_recognized[where due="\<lambda>a. \<not> permissible a" and relevant=wrongful and circumstance=act, OF assms])

lemma a_grasp_of_a_singular_practical_principle_can_differ_in_object_from_the_gifts_penetration_of_divine_things:
  fixes objectOf :: "'h \<Rightarrow> 'o"
    and gift practicalInsight :: "'h"
    and divineThing singularPractical :: "'o"
  assumes "objectOf gift = divineThing"
    "objectOf practicalInsight = singularPractical"
    "divineThing \<noteq> singularPractical"
  shows "gift \<noteq> practicalInsight"
  using assms by metis

lemma one_singular_practical_premise_can_be_called_understood_as_a_principle_and_sensed_as_particular:
  fixes principle singular calledUnderstanding calledInteriorSense :: "'o \<Rightarrow> bool"
    and premise :: "'o"
  assumes "principle premise \<and> singular premise"
    "\<forall> x. principle x \<longrightarrow> calledUnderstanding x"
    "\<forall> x. singular x \<longrightarrow> calledInteriorSense x"
  shows "calledUnderstanding premise \<and> calledInteriorSense premise"
  using assms by blast

lemma the_argument_against_docility_treats_a_condition_shared_by_intellectual_virtues_as_improper_to_any_one:
  fixes intellectual needsTeaching :: "'h \<Rightarrow> bool"
    and peculiar :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "\<forall> h. intellectual h \<longrightarrow> needsTeaching h"
    "(\<forall> h. intellectual h \<longrightarrow> needsTeaching h) \<longrightarrow> \<not> peculiar prudence"
  shows "\<not> peculiar prudence"
  using assms by blast

lemma the_objection_from_natural_disposition_excludes_docility_only_if_it_is_entirely_outside_voluntary_cultivation:
  fixes cultivable integralToVirtue :: "'h \<Rightarrow> bool"
    and docility :: "'h"
  assumes "\<not> cultivable docility"
    "\<forall> h. integralToVirtue h \<longrightarrow> cultivable h"
  shows "\<not> integralToVirtue docility"
  using assms by blast

lemma the_teacher_pupil_objection_assumes_the_person_giving_a_command_cannot_also_be_learning:
  fixes teacher learner prudent docile :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "prudent agent \<longrightarrow> teacher agent"
    "docile agent \<longrightarrow> learner agent"
    "\<forall> p. teacher p \<longrightarrow> \<not> learner p"
  shows "\<not> (prudent agent \<and> docile agent)"
  using assms by blast

lemma the_macrobian_report_of_plotinus_enrolls_docility_among_the_required_parts:
  fixes includedByPlotinus reportedByMacrobius :: "'h \<Rightarrow> bool"
    and docility :: "'h"
  assumes "includedByPlotinus docility"
    "\<forall> h. includedByPlotinus h \<longrightarrow> reportedByMacrobius h"
  shows "includedByPlotinus docility \<and> reportedByMacrobius docility"
  using assms by blast

lemma the_shared_value_of_teaching_is_compatible_with_a_specific_need_created_by_cases_outside_ones_experience:
  fixes encountered teaches learned :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and elder pupil :: "'p"
    and caseInPoint :: "'c"
  assumes "\<not> encountered pupil caseInPoint"
    "encountered elder caseInPoint"
    "teaches elder caseInPoint"
    "\<forall> c. encountered elder c \<longrightarrow> teaches elder c \<longrightarrow> learned pupil c"
  shows "learned pupil caseInPoint \<and> \<not> encountered pupil caseInPoint"
  using assms by (rule learning_from_an_experienced_person_extends_ones_access_to_cases)

lemma a_natural_capacity_to_learn_and_repeated_voluntary_attention_have_different_roles_in_achieved_docility:
  fixes apt attends trained :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "apt first \<and> apt second"
    "attends first \<and> \<not> attends second"
    "\<forall> p. apt p \<longrightarrow> (trained p \<longleftrightarrow> attends p)"
  shows "trained first \<and> \<not> trained second"
  using assms by blast

lemma even_a_person_entrusted_with_decisions_can_need_someone_elses_knowledge_of_a_case:
  fixes notices :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and inCouncil :: "'p \<Rightarrow> bool"
    and leader adviser :: "'p"
    and circumstance :: "'c"
  assumes "inCouncil adviser"
    "notices adviser circumstance"
    "\<not> notices leader circumstance"
  shows "(\<exists> p. inCouncil p \<and> notices p circumstance) \<and> leader \<noteq> adviser"
  using assms by (rule counsel_collects_overlooked_circumstances)

lemma a_restriction_of_ready_discernment_to_demonstrative_middle_terms_would_exclude_it_from_contingent_practical_inquiry:
  fixes demonstrative prudential admitsSagacity :: "'c \<Rightarrow> bool"
    and practicalCase :: "'c"
  assumes "prudential practicalCase"
    "\<forall> c. prudential c \<longrightarrow> \<not> demonstrative c"
    "\<forall> c. admitsSagacity c \<longrightarrow> demonstrative c"
  shows "\<not> admitsSagacity practicalCase"
  using assms by blast

lemma the_objection_about_speed_assumes_every_part_of_good_counsel_must_itself_be_slow:
  fixes quick slow partOfCounsel :: "'a \<Rightarrow> bool"
    and conjecture :: "'a"
  assumes "quick conjecture"
    "\<forall> a. slow a \<longrightarrow> \<not> quick a"
    "\<forall> a. partOfCounsel a \<longrightarrow> slow a"
  shows "\<not> partOfCounsel conjecture"
  using assms by blast

lemma assigning_conjecture_to_rhetoric_excludes_its_prudential_use_only_with_exclusive_jurisdiction:
  fixes rhetorical prudential conjectural :: "'a \<Rightarrow> bool"
    and inference :: "'a"
  assumes "conjectural inference"
    "\<forall> a. conjectural a \<longrightarrow> rhetorical a"
    "\<forall> a. rhetorical a \<longrightarrow> \<not> prudential a"
  shows "\<not> prudential inference"
  using assms by blast

lemma isidores_account_of_solicitude_connects_readiness_with_an_already_ascribed_prudential_act:
  fixes solicitous prudential ready :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "solicitous act"
    "\<forall> a. solicitous a \<longrightarrow> prudential a"
    "\<forall> a. solicitous a \<longrightarrow> ready a"
  shows "\<exists> a. prudential a \<and> ready a"
  using assms by blast

lemma a_hypothesis_about_a_practical_relation_can_explain_an_observation_without_becoming_its_unique_explanation:
  fixes friends commonAdversary :: "'c \<Rightarrow> bool"
    and first second :: "'c"
  assumes "friends first \<and> commonAdversary first"
    "friends second \<and> \<not> commonAdversary second"
  shows "(\<exists> c. friends c \<and> commonAdversary c) \<and> \<not> (\<forall> c. friends c \<longrightarrow> commonAdversary c)"
  using assms by blast

lemma an_unexpected_case_can_call_for_prompt_judgment_even_if_the_general_virtue_of_counsel_allows_slow_inquiry:
  fixes canConsult discoversFitting :: "'c \<Rightarrow> bool"
    and suddenCase :: "'c"
  assumes "\<not> canConsult suddenCase"
    "discoversFitting suddenCase"
  shows "\<not> (\<forall> c. discoversFitting c \<longrightarrow> canConsult c)"
  using assms by (rule a_sudden_case_can_admit_discovery_without_time_to_consult)

lemma a_conjecture_about_a_practical_matter_can_contribute_both_to_rhetoric_and_to_prudence:
  fixes rhetorical prudential conjectural :: "'a \<Rightarrow> bool"
    and inference :: "'a"
  assumes "rhetorical inference \<and> prudential inference"
    "conjectural inference"
  shows "\<exists> a. conjectural a \<and> rhetorical a \<and> prudential a"
  using assms by blast

end
