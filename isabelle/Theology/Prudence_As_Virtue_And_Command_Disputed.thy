theory Prudence_As_Virtue_And_Command_Disputed
  imports Prudence_In_Reason_And_Experience_Disputed Aquinas_IntellectualFaculty
begin

lemma the_objection_from_the_definition_assumes_a_determinant_named_in_every_virtue_cannot_itself_be_a_special_virtue:
  fixes occursInGeneralDefinition specialVirtue :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "occursInGeneralDefinition prudence"
    "\<forall> h. specialVirtue h \<longrightarrow> \<not> occursInGeneralDefinition h"
  shows "\<not> specialVirtue prudence"
  using assms by blast

lemma helping_with_the_means_in_every_virtue_excludes_a_special_virtue_only_if_universal_assistance_is_disqualifying:
  fixes moral specialVirtue :: "'h \<Rightarrow> bool"
    and helps :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "\<forall> h. moral h \<longrightarrow> helps prudence h"
    "\<forall> h. specialVirtue h \<longrightarrow> (\<exists> v. moral v \<and> \<not> helps h v)"
  shows "\<not> specialVirtue prudence"
  using assms by blast

lemma the_range_of_actions_covered_by_prudence_defeats_specialization_only_under_a_material_criterion:
  fixes virtuous :: "'a \<Rightarrow> bool"
    and considers :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and specialVirtue :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "\<forall> a. virtuous a \<longrightarrow> considers prudence a"
    "\<forall> h. specialVirtue h \<longrightarrow> (\<exists> a. virtuous a \<and> \<not> considers h a)"
  shows "\<not> specialVirtue prudence"
  using assms by blast

lemma wisdoms_enumeration_assigns_different_entries_to_prudence_and_justice:
  fixes position :: "'h \<Rightarrow> 'n"
    and prudence justice :: "'h"
    and first second :: "'n"
  assumes "position prudence = first \<and> position justice = second"
    "first \<noteq> second"
  shows "prudence \<noteq> justice"
  using assms by metis

lemma a_definition_restricted_to_moral_virtue_leaves_other_intellectual_virtues_outside_its_domain:
  fixes virtue moral coveredByDefinition :: "'h \<Rightarrow> bool"
    and intellectualHabit :: "'h"
  assumes "virtue intellectualHabit \<and> \<not> moral intellectualHabit"
    "\<forall> h. coveredByDefinition h \<longrightarrow> moral h"
  shows "\<not> (\<forall> h. virtue h \<longrightarrow> coveredByDefinition h)"
  using assms by blast

lemma acting_in_every_species_does_not_by_itself_make_the_thing_that_helps_identical_with_every_species:
  fixes helps :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and influence first second :: "'h"
  assumes "\<forall> h. helps influence h"
    "first \<noteq> second"
  shows "helps influence first \<and> helps influence second \<and> \<not> (\<forall> h. influence = h)"
  using assms by metis

lemma one_action_can_be_the_object_of_reason_as_true_and_of_appetite_as_good:
  fixes matter :: "'h \<Rightarrow> 'm"
    and aspect :: "'h \<Rightarrow> 'f"
    and rationalHabit appetitiveHabit :: "'h"
  assumes "matter rationalHabit = matter appetitiveHabit"
    "aspect rationalHabit \<noteq> aspect appetitiveHabit"
  shows "matter rationalHabit = matter appetitiveHabit \<and> rationalHabit \<noteq> appetitiveHabit"
  using assms by (rule different_formal_objects_distinguish_prudence_from_another_intellectual_habit)

lemma the_objection_about_setting_the_end_transfers_a_relation_between_faculties_to_each_of_their_habits:
  fixes seat :: "'h \<Rightarrow> 'f"
    and ordersFaculty :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and fixesEnd :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and prudence moralVirtue :: "'h"
    and reason appetite :: "'f"
  assumes "seat prudence = reason \<and> seat moralVirtue = appetite"
    "ordersFaculty reason appetite"
    "\<forall> x y. ordersFaculty (seat x) (seat y) \<longrightarrow> fixesEnd x y"
  shows "fixesEnd prudence moralVirtue"
  using assms by metis

lemma the_objection_identifies_the_rule_of_practical_reason_with_the_end_to_which_other_operations_are_ordered:
  fixes orderedTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and moralAction reason prudence :: "'g"
  assumes "orderedTo moralAction reason"
    "reason = prudence"
  shows "orderedTo moralAction prudence"
  using assms by metis

lemma inferring_jurisdiction_over_the_end_from_command_over_means_requires_a_converse:
  fixes commandsMeans governsEnd :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "commandsMeans prudence"
    "\<forall> h. commandsMeans h \<longrightarrow> governsEnd h"
  shows "governsEnd prudence"
  using assms by blast

lemma the_ethics_assigns_right_intention_of_the_end_and_direction_of_means_to_distinct_roles:
  fixes intendsEnd arrangesMeans fixesEnd :: "'h \<Rightarrow> bool"
    and moralVirtue prudence :: "'h"
  assumes "intendsEnd moralVirtue \<and> arrangesMeans prudence"
    "\<forall> h. arrangesMeans h \<longrightarrow> \<not> fixesEnd h"
  shows "intendsEnd moralVirtue \<and> \<not> fixesEnd prudence"
  using assms by blast

lemma the_first_part_identifies_the_habit_grasping_practical_first_principles_used_in_directing_prudence:
  fixes synderesis firstPractical :: "'e"
    and graspedBy :: "'e \<Rightarrow> 'e"
    and naturalHabit power :: "'e \<Rightarrow> bool"
  assumes "graspedBy firstPractical = synderesis"
    "naturalHabit (graspedBy firstPractical)"
    "\<forall> h. naturalHabit h \<longrightarrow> \<not> power h"
  shows "naturalHabit synderesis \<and> \<not> power synderesis"
  using assms by (rule synderesis_is_the_habit_of_practical_first_principles)

lemma an_operation_can_take_its_end_from_natural_reason_while_the_particular_means_is_set_by_prudence:
  fixes fixesEnd choosesMeans :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and naturalReason prudence :: "'h"
    and action :: "'a"
  assumes "fixesEnd naturalReason action"
    "\<not> fixesEnd prudence action"
    "choosesMeans prudence action"
  shows "choosesMeans prudence action \<and> naturalReason \<noteq> prudence"
  using assms by metis

lemma the_direction_of_moral_virtue_by_prudence_can_itself_be_directed_by_an_earlier_principle:
  fixes directs :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and firstPrinciples prudence moralVirtue :: "'h"
  assumes "directs firstPrinciples prudence"
    "directs prudence moralVirtue"
  shows "\<exists> h. directs firstPrinciples h \<and> directs h moralVirtue"
  using assms by blast

lemma the_objection_from_the_mean_as_end_equivocates_between_fixing_the_aim_and_finding_its_instance:
  fixes fixesEnd findsMean :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "\<not> fixesEnd prudence"
    "\<forall> h. findsMean h \<longrightarrow> fixesEnd h"
  shows "\<not> findsMean prudence"
  using assms by blast

lemma the_objection_from_essential_predication_denies_any_external_cause_of_a_trait_under_that_description:
  fixes essential externallyCaused :: "'t \<Rightarrow> bool"
    and seekingTheMean :: "'t"
  assumes "essential seekingTheMean"
    "\<forall> t. essential t \<longrightarrow> \<not> externallyCaused t"
  shows "\<not> externallyCaused seekingTheMean"
  using assms by blast

lemma the_objection_excludes_prudence_by_treating_natural_inclination_and_guidance_by_reason_as_incompatible:
  fixes naturallyInclined guidedByReason :: "'a \<Rightarrow> bool"
    and moralAct :: "'a"
  assumes "naturallyInclined moralAct"
    "\<forall> a. naturallyInclined a \<longrightarrow> \<not> guidedByReason a"
  shows "\<not> guidedByReason moralAct"
  using assms by blast

lemma the_definition_of_moral_virtue_refers_the_determination_of_the_mean_to_what_the_prudent_person_judges:
  fixes prudent :: "'p \<Rightarrow> bool"
    and determinesMean :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and judge :: "'p"
    and situation :: "'c"
  assumes "prudent judge \<and> determinesMean judge situation"
  shows "\<exists> p. prudent p \<and> determinesMean p situation"
  using assms by blast

lemma the_mean_can_be_a_prior_end_while_concrete_circumstances_distinguish_which_response_realizes_it:
  fixes fits reachesMean :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and first second :: "'a"
    and situation :: "'c"
  assumes "fits first situation"
    "\<not> fits second situation"
    "\<forall> a c. reachesMean a c \<longleftrightarrow> fits a c"
  shows "reachesMean first situation \<and> \<not> reachesMean second situation"
  using assms by (rule the_mean_in_a_particular_action_can_be_found_by_reasoning_about_means)

lemma causing_an_instance_of_a_form_can_presuppose_what_belongs_to_that_form_essentially:
  fixes instanceOfVirtue seeksMean produced :: "'c \<Rightarrow> bool"
    and episode :: "'c"
  assumes "instanceOfVirtue episode \<and> produced episode"
    "\<forall> c. instanceOfVirtue c \<longrightarrow> seeksMean c"
  shows "\<exists> c. produced c \<and> seeksMean c"
  using assms by blast

lemma one_invariant_response_cannot_realize_two_different_circumstantial_means:
  fixes fittingResponse :: "'c \<Rightarrow> 'a" and first second :: 'c
  assumes "fittingResponse first \<noteq> fittingResponse second"
  shows "\<not> (\<exists>fixedResponse. \<forall>c. fittingResponse c = fixedResponse)"
  using assms by metis

lemma inferring_that_command_is_secondary_from_augustines_warning_requires_the_reported_act_to_be_exclusive:
  fixes principal :: "'a \<Rightarrow> bool"
    and caution command :: "'a"
  assumes "principal caution"
    "\<forall> x y. principal x \<longrightarrow> principal y \<longrightarrow> x = y"
    "caution \<noteq> command"
  shows "\<not> principal command"
  using assms by blast

lemma aristotles_description_of_good_counsel_excludes_command_only_if_it_names_the_unique_principal_act:
  fixes principal :: "'a \<Rightarrow> bool"
    and counsel command :: "'a"
  assumes "principal counsel"
    "\<forall> x. principal x \<longrightarrow> x = counsel"
    "command \<noteq> counsel"
  shows "principal counsel \<and> \<not> principal command"
  using assms by blast

lemma treating_every_command_as_elicited_by_will_excludes_it_from_the_habit_seated_in_reason_under_the_proposed_division:
  fixes exclusivelyVolitional elicitedByReason actOfPrudence :: "'a \<Rightarrow> bool"
    and command :: "'a"
  assumes "exclusivelyVolitional command"
    "\<forall> a. exclusivelyVolitional a \<longrightarrow> \<not> elicitedByReason a"
    "\<forall> a. actOfPrudence a \<longrightarrow> elicitedByReason a"
  shows "\<not> actOfPrudence command"
  using assms by blast

lemma aristotles_predication_of_a_directive_character_supports_ascribing_command_to_prudence:
  fixes directive hasCommand :: "'h \<Rightarrow> bool"
    and prudence :: "'h"
  assumes "directive prudence"
    "\<forall> h. directive h \<longrightarrow> hasCommand h"
  shows "hasCommand prudence"
  using assms by blast

lemma the_scope_of_command_can_include_avoidance_as_well_as_pursuit:
  fixes commanded avoids pursues :: "'a \<Rightarrow> bool"
    and precaution :: "'a"
  assumes "commanded precaution \<and> avoids precaution"
    "\<forall> a. avoids a \<longrightarrow> \<not> pursues a"
  shows "\<not> (\<forall> a. commanded a \<longrightarrow> pursues a)"
  using assms by blast

lemma the_ordering_of_counsel_and_judgment_to_command_allows_the_good_counselor_to_have_a_further_directive_act:
  fixes perfectedAct :: "'h \<Rightarrow> 'a"
    and ordered :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and subordinate :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and counsel verdict prudence :: "'h"
  assumes "ordered (perfectedAct counsel) (perfectedAct prudence)"
    "ordered (perfectedAct verdict) (perfectedAct prudence)"
    "\<forall> x y. ordered (perfectedAct x) (perfectedAct y) \<longrightarrow> subordinate x y"
  shows "subordinate counsel prudence \<and> subordinate verdict prudence"
  using assms by (rule counsel_and_judgment_are_ordered_to_command)

lemma command_can_be_rational_in_its_ordering_while_presupposing_the_movement_of_will:
  fixes command orders moves rational presupposesWill :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<forall> x. command x \<longrightarrow> orders x \<and> moves x"
    "\<forall> x. orders x \<longrightarrow> rational x"
    "\<forall> x. moves x \<longrightarrow> presupposesWill x"
    "command act"
  shows "rational act \<and> presupposesWill act"
  using assms by (rule command_as_rational_motion)

end
