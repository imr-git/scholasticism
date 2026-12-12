theory The_Decalogue_And_The_Direction_Of_Justice_Disputed
  imports Patient_Endurance_And_Care_For_Tomorrow_Disputed Prudence_Precepts
begin

lemma the_objection_from_rank_assumes_the_primary_precepts_name_the_highest_directing_virtue_as_their_special_subject:
  fixes principalVirtue directlyNamed :: "'v \<Rightarrow> bool"
    and prudence :: "'v"
  assumes "principalVirtue prudence"
    "\<forall> v. principalVirtue v \<longrightarrow> directlyNamed v"
  shows "directlyNamed prudence"
  using assms by blast

lemma the_gospel_command_to_be_prudent_entails_a_distinct_decalogue_entry_only_under_a_converse_inclusion:
  fixes gospel decalogue :: "'p \<Rightarrow> bool"
    and prudentAsSerpents :: "'p"
  assumes "gospel prudentAsSerpents"
    "\<forall> p. gospel p \<longrightarrow> decalogue p"
  shows "decalogue prudentAsSerpents"
  using assms by blast

lemma the_objection_from_proverbs_assumes_an_instruction_ordered_to_the_decalogue_must_itself_be_one_of_its_precepts:
  fixes orderedToDecalogue statedInDecalogue :: "'p \<Rightarrow> bool"
    and proverbialInstruction :: "'p"
  assumes "orderedToDecalogue proverbialInstruction"
    "\<forall> p. orderedToDecalogue p \<longrightarrow> statedInDecalogue p"
  shows "statedInDecalogue proverbialInstruction"
  using assms by blast

datatype law_subject = NamedCommand decalogue_command | PrudenceAsDirectSubject
fun in_subject_tables :: "law_subject \<Rightarrow> bool" where
  "in_subject_tables (NamedCommand c) = (c \<in> set (first_table @ second_table))"
| "in_subject_tables PrudenceAsDirectSubject = False"

lemma the_ten_named_decalogue_subjects_leave_no_separate_entry_directly_naming_prudence:
  "(\<forall>c. in_subject_tables (NamedCommand c)) \<and> \<not> in_subject_tables PrudenceAsDirectSubject"
proof
  have names: "\<forall>c. c \<in> set (first_table @ second_table)"
    by (rule conjunct2[OF conjunct2[OF augustinian_numbering_covers_ten]])
  show "\<forall>c. in_subject_tables (NamedCommand c)" using names by simp
  show "\<not> in_subject_tables PrudenceAsDirectSubject" by simp
qed

lemma priority_in_directing_virtue_need_not_be_priority_in_expressing_a_debt_which_a_precept_makes_explicit:
  fixes higherInDirection moreDirectlyConcernsDebt :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and prudence justice :: "'v"
  assumes "higherInDirection prudence justice"
    "moreDirectlyConcernsDebt justice prudence"
    "\<forall> x y. moreDirectlyConcernsDebt x y \<longrightarrow> \<not> moreDirectlyConcernsDebt y x"
  shows "higherInDirection prudence justice \<and> \<not> moreDirectlyConcernsDebt prudence justice"
  using assms by blast

lemma gospel_instruction_can_explicitly_reach_means_as_well_as_ends_without_requiring_the_same_narrower_list_of_subjects:
  fixes teachesEnds teachesMeans gospel :: "'p \<Rightarrow> bool"
    and instruction :: "'p"
  assumes "teachesMeans instruction \<and> \<not> teachesEnds instruction"
    "\<forall> p. teachesMeans p \<longrightarrow> gospel p"
  shows "gospel instruction \<and> \<not> teachesEnds instruction"
  using assms by blast

lemma further_old_testament_directions_may_be_ordered_to_a_decalogue_end_through_an_intermediate_practical_consequence:
  fixes entails :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and principle command practicalConsequence :: "'p"
  assumes "entails principle command"
    "entails command practicalConsequence"
    "\<forall> x y z. entails x y \<longrightarrow> entails y z \<longrightarrow> entails x z"
  shows "entails principle practicalConsequence"
  using assms by (rule the_decalogue_mediates_two_orders_of_inference)

lemma the_comparison_of_false_weights_with_direct_imprudence_assumes_equal_explicit_treatment_for_every_opposition_to_prudence:
  fixes opposedToPrudence expresslyProhibited :: "'v \<Rightarrow> bool"
    and fraud rashness :: "'v"
  assumes "expresslyProhibited fraud"
    "opposedToPrudence fraud \<and> opposedToPrudence rashness"
    "\<forall> x y. opposedToPrudence x \<longrightarrow> opposedToPrudence y \<longrightarrow> expresslyProhibited x \<longrightarrow> expresslyProhibited y"
  shows "expresslyProhibited rashness"
  using assms by blast

lemma a_separate_commercial_prohibition_is_exhaustive_only_if_every_other_kind_of_fraud_is_excluded_from_the_general_prohibition:
  fixes fraud commercial prohibited :: "'a \<Rightarrow> bool"
    and noncommercialCase :: "'a"
  assumes "fraud noncommercialCase \<and> \<not> commercial noncommercialCase"
    "\<forall> a. prohibited a \<longrightarrow> commercial a"
  shows "\<exists> a. fraud a \<and> \<not> prohibited a"
  using assms by blast

lemma the_objection_assumes_an_explicit_prohibition_of_a_vice_requires_an_explicit_precept_naming_its_opposed_virtue:
  fixes prohibition preceptOfOpposite :: "'v \<Rightarrow> bool"
    and cunning :: "'v"
  assumes "\<not> preceptOfOpposite cunning"
    "\<forall> v. prohibition v \<longrightarrow> preceptOfOpposite v"
  shows "\<not> prohibition cunning"
  using assms by blast

lemma the_laws_cited_against_false_accusation_and_false_weights_provide_distinct_examples_of_express_prohibition:
  fixes expresslyForbidden :: "'a \<Rightarrow> bool"
    and falseAccusation falseWeights :: "'a"
  assumes "expresslyForbidden falseAccusation"
    "expresslyForbidden falseWeights"
    "falseAccusation \<noteq> falseWeights"
  shows "\<exists> a b. a \<noteq> b \<and> expresslyForbidden a \<and> expresslyForbidden b"
  using assms by blast

lemma a_prohibition_on_injury_to_another_can_reach_the_executed_injustice_without_naming_every_prior_fault_of_practical_deliberation:
  fixes violatesDue prohibited executedFraud :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "executedFraud act"
    "\<forall> a. executedFraud a \<longrightarrow> violatesDue a"
    "\<forall> a. violatesDue a \<longrightarrow> prohibited a"
  shows "prohibited act"
  using assms by (rule the_injustice_of_deception_can_be_prohibited_in_its_execution)

lemma one_commercially_specific_prohibition_can_coexist_with_a_general_rule_covering_noncommercial_injustice:
  fixes unjust commercial forbidden :: "'a \<Rightarrow> bool"
    and exchange other :: "'a"
  assumes "unjust exchange \<and> commercial exchange \<and> unjust other \<and> \<not> commercial other"
    "\<forall> a. unjust a \<longrightarrow> forbidden a"
  shows "(\<exists> a. commercial a \<and> forbidden a) \<and> (\<exists> a. \<not> commercial a \<and> forbidden a)"
  using assms by blast

lemma the_prudent_direction_of_an_act_commanded_by_justice_is_compatible_with_no_separate_prudence_heading:
  fixes statedInDecalogue directsPrudence needsPrudence :: "'c \<Rightarrow> bool"
    and command :: "'c"
  assumes "statedInDecalogue command"
    "\<forall> c. statedInDecalogue c \<longrightarrow> needsPrudence c"
    "\<not> directsPrudence command"
  shows "needsPrudence command \<and> \<not> directsPrudence command"
  using assms by (rule general_commands_can_depend_on_prudence_in_their_application)

end
