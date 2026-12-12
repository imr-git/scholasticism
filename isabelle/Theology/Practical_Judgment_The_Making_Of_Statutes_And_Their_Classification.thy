theory Practical_Judgment_The_Making_Of_Statutes_And_Their_Classification
  imports Moral_Human_Legislation Common_Moral_Principles_Exceptional_Cases_And_Renewal_Of_Judgment
begin

lemma the_superiority_of_voluntary_formation_makes_legal_discipline_redundant_only_if_advice_reaches_everyone_who_needs_formation:
  fixes learner :: "'p"
    and needsFormation adviceSuffices needsLaw :: "'p \<Rightarrow> bool"
  assumes "needsFormation learner"
    "\<forall> p. needsFormation p \<longrightarrow> adviceSuffices p"
    "\<forall> p. adviceSuffices p \<longrightarrow> \<not> needsLaw p"
  shows "\<not> needsLaw learner"
  using assms by blast

lemma the_success_of_admonition_with_a_well_disposed_learner_does_not_establish_its_sufficiency_for_a_recalcitrant_learner:
  fixes willing resistant :: "'p"
    and adviceSuffices initiallyRestrained repeated prepared :: "'p \<Rightarrow> bool"
  assumes "adviceSuffices willing"
    "\<not> adviceSuffices resistant"
    "initiallyRestrained resistant"
    "\<forall> p. initiallyRestrained p \<longrightarrow> repeated p"
    "\<forall> p. repeated p \<longrightarrow> prepared p"
  shows "(adviceSuffices willing \<and> \<not> adviceSuffices resistant) \<and> prepared resistant \<and> willing \<noteq> resistant"
proof -
  note preparation = discipline_of_law_can_prepare_voluntary_habit[where a=resistant and initiallyRestrained=initiallyRestrained and repeatedGood=repeated and preparedForHabit=prepared, OF assms(3-5)]
  from preparation assms(1,2) show ?thesis by auto
qed

lemma the_description_of_a_judge_as_living_justice_does_not_by_itself_establish_that_every_actual_judge_exceeds_a_general_rule:
  fixes judge :: "'j"
    and livingJustice enablesDiscretion :: "'j \<Rightarrow> bool"
  assumes "livingJustice judge"
    "\<forall> j. livingJustice j \<longrightarrow> enablesDiscretion j"
  shows "enablesDiscretion judge"
  using assms by blast

lemma scarcity_of_wise_judges_pressure_of_time_and_a_personal_stake_give_separate_reasons_to_settle_general_matters_in_advance:
  fixes caseJudgment generalRule :: "'m"
    and requiresManyWise limitedTime vulnerableToBias :: "'m \<Rightarrow> bool"
  assumes "requiresManyWise caseJudgment \<and> limitedTime caseJudgment \<and> vulnerableToBias caseJudgment"
    "\<not> requiresManyWise generalRule \<and> \<not> limitedTime generalRule \<and> \<not> vulnerableToBias generalRule"
  shows "(\<exists> m. requiresManyWise m \<and> limitedTime m \<and> vulnerableToBias m) \<and> (\<exists> m. \<not> requiresManyWise m \<and> \<not> limitedTime m \<and> \<not> vulnerableToBias m) \<and> caseJudgment \<noteq> generalRule"
  using assms by metis

lemma the_singularity_of_actions_defeats_general_legislation_only_if_a_rule_must_itself_decide_every_future_question_of_fact:
  fixes future :: "'c"
    and decidableInAdvance :: "'c \<Rightarrow> bool"
    and generalLawSuffices :: "bool"
  assumes "\<not> decidableInAdvance future"
    "generalLawSuffices \<longrightarrow> (\<forall> c. decidableInAdvance c)"
  shows "\<not> generalLawSuffices"
  using assms by blast

lemma a_general_rule_can_supply_the_norm_while_the_judge_determines_whether_its_condition_has_occurred:
  fixes dispute :: "'c"
    and established happened consequenceDue :: "'c \<Rightarrow> bool"
  assumes "established dispute"
    "\<forall> c. established c \<longrightarrow> happened c"
    "\<forall> c. happened c \<longrightarrow> consequenceDue c"
  shows "happened dispute \<and> consequenceDue dispute"
  using assms by blast

lemma isidores_protection_of_the_innocent_supplies_a_public_reason_for_law_even_before_the_recalcitrant_have_become_virtuous:
  fixes citizen offender :: "'p"
    and safeguarded improved :: "'p \<Rightarrow> bool"
    and restrained :: "'p \<Rightarrow> bool"
  assumes "restrained offender"
    "\<forall> p. restrained p \<longrightarrow> safeguarded citizen"
    "\<not> improved offender"
  shows "safeguarded citizen \<and> \<not> improved offender"
  using assms by blast

lemma initial_indifference_between_two_legal_choices_excludes_natural_derivation_if_derivation_always_selects_a_unique_option:
  fixes first second :: "'s"
    and permissible :: "'s \<Rightarrow> bool"
    and derived :: "bool"
  assumes "permissible first \<and> permissible second"
    "first \<noteq> second"
    "derived \<longrightarrow> (\<forall> x y. permissible x \<longrightarrow> permissible y \<longrightarrow> x = y)"
  shows "\<not> derived"
  using assms by blast

lemma determination_can_give_a_selected_option_legal_force_when_the_natural_requirement_also_allowed_an_alternative:
  fixes first second :: "'s"
    and admissible selected binding :: "'s \<Rightarrow> bool"
  assumes "admissible first \<and> admissible second"
    "selected first \<and> \<not> selected second"
    "\<forall> s. binding s \<longleftrightarrow> selected s"
  shows "(first \<noteq> second \<and> \<not> (\<forall> s. admissible s \<longrightarrow> selected s)) \<and> binding first \<and> \<not> binding second"
proof -
  note choice = a_general_requirement_can_leave_several_determinations_open[where x=first and y=second and admissible=admissible and selected=selected, OF assms(1,2)]
  from choice assms(2,3) show ?thesis by blast
qed

lemma distinguishing_positive_from_natural_law_excludes_their_derivation_relation_only_if_every_derivative_is_a_natural_conclusion:
  fixes statute :: "'n"
    and derived conclusion natural :: "'n \<Rightarrow> bool"
  assumes "\<not> natural statute"
    "\<forall> n. derived n \<longrightarrow> conclusion n"
    "\<forall> n. conclusion n \<longrightarrow> natural n"
  shows "\<not> derived statute"
  using assms by blast

lemma a_positive_determination_can_derive_its_range_of_options_from_the_natural_rule_without_itself_being_a_deduction_from_that_rule:
  fixes statute :: "'n"
    and determination derived deduced :: "'n \<Rightarrow> bool"
  assumes "determination statute"
    "\<forall> n. determination n \<longrightarrow> derived n"
    "\<not> deduced statute"
  shows "(derived statute \<and> \<not> deduced statute) \<and> \<not> (\<forall> n. derived n \<longrightarrow> deduced n)"
  using assms by blast

lemma divergent_positive_laws_exclude_derivation_from_one_natural_source_if_each_source_admits_only_one_determination:
  fixes first second :: "'p"
    and lawFor :: "'p \<Rightarrow> 'n"
    and derivedFromSameSource :: "bool"
  assumes "lawFor first \<noteq> lawFor second"
    "derivedFromSameSource \<longrightarrow> lawFor first = lawFor second"
  shows "\<not> derivedFromSameSource"
  using assms by blast

lemma different_civil_determinations_can_fit_different_conditions_under_one_common_requirement:
  fixes first second :: "'c"
    and optionFor :: "'c \<Rightarrow> 's"
    and fits :: "'c \<Rightarrow> 's \<Rightarrow> bool"
  assumes "fits first (optionFor first) \<and> fits second (optionFor second)"
    "optionFor first \<noteq> optionFor second"
  shows "(\<exists> s. fits first s) \<and> (\<exists> s. fits second s) \<and> first \<noteq> second"
  using assms by metis

lemma julians_observation_that_some_inherited_enactments_lack_a_giveable_reason_tests_the_assumption_that_every_derivation_is_demonstrable:
  fixes inherited :: "'n"
    and derived reasonCanBeGiven :: "'n \<Rightarrow> bool"
  assumes "\<not> reasonCanBeGiven inherited"
    "\<forall> n. derived n \<longrightarrow> reasonCanBeGiven n"
  shows "\<not> derived inherited"
  using assms by blast

lemma the_experienced_judgment_which_selects_a_fitting_detail_can_be_reasonable_without_a_demonstration_that_it_is_the_only_fitting_choice:
  fixes option :: "'s"
    and judgedFitting reasonable demonstrativelyUnique :: "'s \<Rightarrow> bool"
  assumes "judgedFitting option"
    "\<forall> s. judgedFitting s \<longrightarrow> reasonable s"
    "\<not> demonstrativelyUnique option"
  shows "(reasonable option \<and> \<not> demonstrativelyUnique option) \<and> \<not> (\<forall> s. reasonable s \<longrightarrow> demonstrativelyUnique s)"
  using assms by blast

lemma ciceros_sequence_from_nature_through_custom_to_statute_makes_a_positive_sanction_compatible_with_a_natural_origin:
  fixes norm :: "'n"
    and natural customary sanctioned :: "'n \<Rightarrow> bool"
  assumes "natural norm"
    "customary norm"
    "\<forall> n. natural n \<longrightarrow> customary n \<longrightarrow> sanctioned n"
  shows "(natural norm \<and> sanctioned norm) \<and> \<not> (\<forall> n. sanctioned n \<longrightarrow> \<not> natural n)"
  using assms by blast

lemma a_shorter_list_of_principles_makes_a_longer_list_redundant_only_if_clarifying_the_applications_adds_no_content:
  fixes clarity :: "'q"
    and fallsUnderEarlier redundant :: "'q \<Rightarrow> bool"
  assumes "fallsUnderEarlier clarity"
    "\<forall> q. fallsUnderEarlier q \<longrightarrow> redundant q"
  shows "redundant clarity"
  using assms by blast

lemma the_inclusion_of_justice_in_honestum_would_exclude_an_independent_reason_for_listing_it_only_if_every_named_part_were_redundant:
  fixes justice honorable :: "'q"
    and partOf :: "'q \<Rightarrow> 'q \<Rightarrow> bool"
    and redundant :: "'q \<Rightarrow> bool"
  assumes "partOf justice honorable"
    "\<forall> q. partOf q honorable \<longrightarrow> redundant q"
  shows "redundant justice"
  using assms by blast

lemma distinguishing_a_written_law_from_custom_excludes_conformity_to_custom_only_if_conformity_requires_identity:
  fixes law custom :: "'x"
    and agrees :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
  assumes "law \<noteq> custom"
    "\<forall> x y. agrees x y \<longrightarrow> x = y"
  shows "\<not> agrees law custom"
  using assms by blast

lemma identifying_every_requirement_for_an_end_with_utility_leaves_no_distinct_task_for_necessity_in_the_list:
  fixes legalNecessary absolute towardEnd useful :: "'q \<Rightarrow> bool"
  assumes "\<forall> q. legalNecessary q \<longrightarrow> absolute q \<or> towardEnd q"
    "\<forall> q. legalNecessary q \<longrightarrow> \<not> absolute q"
    "\<forall> q. towardEnd q \<longrightarrow> useful q"
  shows "\<forall> q. legalNecessary q \<longrightarrow> useful q"
  using assms by blast

lemma the_detailed_requirements_of_law_distinguish_respect_for_divine_good_the_capacity_of_subjects_and_their_common_welfare:
  fixes rule :: "'n"
    and fittingReligion withinCapacity avoidsHarm obtainsGood clear publicWelfare :: "'n \<Rightarrow> bool"
  assumes "fittingReligion rule"
    "withinCapacity rule"
    "avoidsHarm rule \<and> obtainsGood rule \<and> clear rule"
    "\<forall> n. avoidsHarm n \<longrightarrow> obtainsGood n \<longrightarrow> clear n \<longrightarrow> publicWelfare n"
  shows "(fittingReligion rule \<and> withinCapacity rule) \<and> publicWelfare rule"
proof -
  note welfare = legislative_qualities_follow_the_end_of_law[where l=rule and removesHarm=avoidsHarm and promotesGood=obtainsGood and clear=clear and supportsWelfare=publicWelfare, OF assms(3,4)]
  from welfare assms(1,2) show ?thesis by blast
qed

lemma the_widespread_use_of_the_law_of_nations_does_not_distinguish_it_from_what_is_natural_if_the_classification_uses_geographical_extent_alone:
  fixes practice :: "'n"
    and widespread natural :: "'n \<Rightarrow> bool"
  assumes "widespread practice"
    "\<forall> n. widespread n \<longrightarrow> natural n"
  shows "natural practice"
  using assms by blast

lemma a_common_conclusion_of_human_reason_can_belong_to_the_law_of_nations_without_being_an_inclination_shared_by_all_animals:
  fixes exchange :: "'n"
    and easilyDerived commonlyAccepted sharedWithAnimals :: "'n \<Rightarrow> bool"
  assumes "easilyDerived exchange"
    "\<forall> n. easilyDerived n \<longrightarrow> commonlyAccepted n"
    "\<not> sharedWithAnimals exchange"
  shows "(commonlyAccepted exchange \<and> \<not> sharedWithAnimals exchange) \<and> \<not> (\<forall> n. commonlyAccepted n \<longrightarrow> sharedWithAnimals n)"
  using assms by blast

lemma equal_binding_force_does_not_distinguish_statutes_and_plebiscites_if_force_is_the_only_formal_ground_for_the_division:
  fixes statute plebiscite :: "'n"
    and force :: "'n \<Rightarrow> 'f"
    and kind :: "'n \<Rightarrow> 'k"
  assumes "force statute = force plebiscite"
    "\<forall> x y. force x = force y \<longrightarrow> kind x = kind y"
  shows "kind statute = kind plebiscite"
  using assms by blast

lemma enumerating_a_rule_for_every_office_would_require_a_special_legal_division_for_an_office_outside_isidores_list:
  fixes otherOffice :: "'o"
    and occupation namedDivision :: "'o \<Rightarrow> bool"
  assumes "occupation otherOffice"
    "\<not> namedDivision otherOffice"
  shows "\<not> (\<forall> office. occupation office \<longrightarrow> namedDivision office)"
  using assms by blast

lemma a_division_by_the_identity_of_a_legislator_alone_would_fail_the_requirement_of_an_intrinsic_basis:
  fixes personalName :: "'d"
    and accidental intrinsic :: "'d \<Rightarrow> bool"
  assumes "accidental personalName"
    "\<forall> d. intrinsic d \<longrightarrow> \<not> accidental d"
  shows "\<not> intrinsic personalName"
  using assms by blast

lemma legal_force_can_remain_equal_across_two_enactments_whose_sources_or_subject_matters_give_them_different_kinds:
  fixes first second :: "'n"
    and matter :: "'n \<Rightarrow> 'a"
    and kind :: "'n \<Rightarrow> 'k"
    and force :: "'n \<Rightarrow> 'f"
  assumes "matter first \<noteq> matter second"
    "\<forall> a b. kind a = kind b \<longrightarrow> matter a = matter b"
    "force first = force second"
  shows "(force first = force second \<and> kind first \<noteq> kind second) \<and> \<not> (\<forall> x y. force x = force y \<longrightarrow> kind x = kind y)"
proof -
  note kinds = a_statute_can_be_divided_by_its_matter_despite_its_name[where x=first and y=second and matter=matter and kind=kind, OF assms(1,2)]
  from kinds assms(3) show ?thesis by blast
qed

end
