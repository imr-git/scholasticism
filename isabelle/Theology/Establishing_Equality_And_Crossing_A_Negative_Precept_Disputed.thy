theory Establishing_Equality_And_Crossing_A_Negative_Precept_Disputed
  imports Restitution_Instrumental_Causes_And_The_Borrowers_Consent_Disputed Justice_In_Act_And_Omission
begin

lemma the_objection_from_all_virtues_targets_good_and_evil_before_the_due_to_a_neighbor_is_specified:
  fixes doesGood justice :: "'v \<Rightarrow> bool"
    and otherVirtue :: "'v"
  assumes "doesGood otherVirtue"
    "\<not> justice otherVirtue"
  shows "\<not> (\<forall> v. doesGood v \<longrightarrow> justice v)"
  using assms by blast

lemma the_psalm_gloss_objection_assumes_avoidance_is_only_the_absence_of_an_outward_wrong:
  fixes absenceOnly merits partOfVirtue :: "'a \<Rightarrow> bool"
    and avoidance :: "'a"
  assumes "absenceOnly avoidance"
    "\<forall> a. absenceOnly a \<longrightarrow> \<not> merits a"
    "\<forall> a. partOfVirtue a \<longrightarrow> merits a"
  shows "\<not> partOfVirtue avoidance"
  using assms by blast

lemma the_objection_from_inclusion_needs_two_distinguishable_functions_to_be_mutually_exclusive:
  fixes givesDue avoidsFurtherInjury :: "'a \<Rightarrow> bool"
    and inactiveCase :: "'a"
  assumes "\<forall> a. givesDue a \<longrightarrow> avoidsFurtherInjury a"
    "avoidsFurtherInjury inactiveCase"
    "\<not> givesDue inactiveCase"
  shows "(\<forall> a. givesDue a \<longrightarrow> avoidsFurtherInjury a) \<and> \<not> (\<forall> a. avoidsFurtherInjury a \<longrightarrow> givesDue a)"
  using assms by blast

lemma augustines_twofold_description_assigns_both_positive_and_negative_requirements_to_legal_justice:
  fixes legalJustice givesDue avoidsInjury :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "legalJustice act"
    "\<forall> a. legalJustice a \<longrightarrow> givesDue a \<and> avoidsInjury a"
  shows "givesDue act \<and> avoidsInjury act"
  using assms by blast

lemma establishing_an_equality_and_preserving_it_apply_at_different_points_in_a_just_relation:
  fixes repaired preserved balanced :: "'s \<Rightarrow> bool"
    and presentState nextState :: "'s"
  assumes "repaired presentState"
    "\<forall> s. repaired s \<longrightarrow> balanced s"
    "preserved nextState"
    "balanced presentState \<longrightarrow> preserved nextState \<longrightarrow> balanced nextState"
  shows "balanced presentState \<and> balanced nextState"
  using assms by (rule establishing_and_preserving_an_equality_are_complementary_offices)

lemma the_willed_rejection_of_a_wrong_and_bare_nonoccurrence_are_not_equivalent:
  fixes noInjury repudiatesWrong :: "'a \<Rightarrow> bool"
    and indifferent resistance :: "'a"
  assumes "noInjury indifferent"
    "\<not> repudiatesWrong indifferent"
    "repudiatesWrong resistance"
  shows "(\<exists> a. repudiatesWrong a) \<and> \<not> (\<forall> a. noInjury a \<longrightarrow> repudiatesWrong a)"
  using assms by blast

lemma a_necessary_condition_of_the_complete_act_can_be_distinguished_from_what_completes_it:
  fixes completeAct avoidsWrong :: "'a \<Rightarrow> bool"
    and incompleteCase :: "'a"
  assumes "\<forall> a. completeAct a \<longrightarrow> avoidsWrong a"
    "avoidsWrong incompleteCase"
    "\<not> completeAct incompleteCase"
  shows "(\<forall> a. completeAct a \<longrightarrow> avoidsWrong a) \<and> \<not> (\<forall> a. avoidsWrong a \<longrightarrow> completeAct a)"
  using assms by blast

lemma ambroses_general_definition_uses_transgression_at_the_level_of_a_common_description:
  fixes sin strictTransgression :: "'a \<Rightarrow> bool"
    and otherCase :: "'a"
  assumes "sin otherCase"
    "\<not> strictTransgression otherCase"
  shows "\<not> (\<forall> a. sin a \<longrightarrow> strictTransgression a)"
  using assms by blast

lemma the_objection_about_custom_needs_an_example_of_a_binding_custom_outside_the_relevant_scope_of_law:
  fixes violatesCustom violatesDivineLaw :: "'a \<Rightarrow> bool"
    and allegedCase :: "'a"
  assumes "violatesCustom allegedCase"
    "\<not> violatesDivineLaw allegedCase"
  shows "\<not> (\<forall> a. violatesCustom a \<longrightarrow> violatesDivineLaw a)"
  using assms by blast

lemma one_formal_description_can_apply_across_several_otherwise_distinct_material_classes:
  fixes materialKind :: "'a \<Rightarrow> 'k"
    and crossesLimit :: "'a \<Rightarrow> bool"
    and one other :: "'a"
  assumes "crossesLimit one"
    "crossesLimit other"
    "materialKind one \<noteq> materialKind other"
  shows "\<exists> x y. crossesLimit x \<and> crossesLimit y \<and> materialKind x \<noteq> materialKind y"
  using assms by blast

lemma the_contrary_identifies_a_special_respect_of_opposition_to_justice:
  fixes contemptOfPrecept contraryToLegalJustice :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "contemptOfPrecept act"
    "\<forall> a. contemptOfPrecept a \<longrightarrow> contraryToLegalJustice a"
  shows "contraryToLegalJustice act"
  using assms by blast

lemma a_material_description_common_to_sins_and_a_formal_description_of_a_particular_wrong_can_differ_in_extension:
  fixes underGeneralDescription underSpecialDescription :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "underGeneralDescription act"
    "\<not> underSpecialDescription act"
  shows "\<not> (\<forall> a. underGeneralDescription a \<longrightarrow> underSpecialDescription a)"
  using assms by blast

lemma a_binding_honest_custom_can_bear_the_force_of_a_precept_within_aquinass_account:
  fixes honestBindingCustom forceOfPrecept withinNormativeField :: "'c \<Rightarrow> bool"
    and custom :: "'c"
  assumes "honestBindingCustom custom"
    "\<forall> c. honestBindingCustom c \<longrightarrow> forceOfPrecept c"
    "\<forall> c. forceOfPrecept c \<longrightarrow> withinNormativeField c"
  shows "withinNormativeField custom"
  using assms by blast

lemma the_neglect_of_a_positive_duty_can_be_distinguished_from_a_breach_under_a_negative_precept:
  fixes crossesNegativeLimit transgression :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "\<not> crossesNegativeLimit omission"
    "\<forall> a. transgression a \<longrightarrow> crossesNegativeLimit a"
  shows "\<not> transgression omission"
  using assms by (rule transgression_of_a_prohibition_requires_crossing_a_set_limit)

end
