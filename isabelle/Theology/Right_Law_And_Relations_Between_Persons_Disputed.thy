theory Right_Law_And_Relations_Between_Persons_Disputed
  imports The_Decalogue_And_The_Direction_Of_Justice_Disputed Justice_And_Right
begin

lemma taking_celsus_on_the_art_of_the_good_and_equitable_as_a_univocal_definition_of_ius_excludes_the_just_object:
  fixes art objectOfJustice :: "'e \<Rightarrow> bool"
    and ius :: "'e"
  assumes "art ius"
    "\<forall> x. art x \<longrightarrow> \<not> objectOfJustice x"
  shows "\<not> objectOfJustice ius"
  using assms by blast

lemma the_objection_from_lex_treats_a_use_of_ius_for_legislation_as_excluding_the_sense_of_a_just_object:
  fixes juridical objectOfJustice :: "'e \<Rightarrow> bool"
    and lex :: "'e"
  assumes "juridical lex"
    "\<not> objectOfJustice lex"
  shows "\<not> (\<forall> x. juridical x \<longrightarrow> objectOfJustice x)"
  using assms by blast

lemma restricting_ius_to_human_matters_leaves_a_divine_service_outside_that_scope_in_the_objection:
  fixes belongsToJustice divineService humanIus :: "'a \<Rightarrow> bool"
    and service :: "'a"
  assumes "belongsToJustice service \<and> divineService service"
    "\<forall> a. divineService a \<longrightarrow> \<not> humanIus a"
  shows "\<not> (\<forall> a. belongsToJustice a \<longrightarrow> humanIus a)"
  using assms by blast

lemma isidores_gloss_of_ius_as_iustum_combines_with_aristotles_account_of_justice_producing_just_works:
  fixes objectOfJustice :: "'e \<Rightarrow> bool"
    and ius justWork :: "'e"
  assumes "ius = justWork"
    "objectOfJustice justWork"
  shows "objectOfJustice ius"
  using assms by metis

record judicial_verdict =
  court_issued :: bool
  amount_due :: nat
  amount_awarded :: nat

definition satisfies_claim :: "judicial_verdict \<Rightarrow> bool" where
  "satisfies_claim v = meets_due (amount_due v) (amount_awarded v)"

lemma juridical_office_and_the_name_of_its_verdict_do_not_guarantee_a_just_verdict:
  "\<exists>v. court_issued v \<and> \<not> satisfies_claim v"
  by (rule exI[where x="\<lparr>court_issued = True, amount_due = 2, amount_awarded = 1\<rparr>"])
     (simp add: satisfies_claim_def meets_due_def)

lemma a_written_rule_can_specify_the_just_performance_without_itself_being_that_performance:
  fixes written performed :: "'e \<Rightarrow> bool"
    and specifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and rule work :: "'e"
  assumes "written rule \<and> \<not> performed rule"
    "performed work"
    "specifies rule work"
  shows "specifies rule work \<and> rule \<noteq> work"
  using assms by metis

lemma doing_all_within_ones_power_can_fall_short_of_equal_repayment_to_god:
  fixes withinPower equalReturn performed :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "withinPower response \<and> performed response"
    "\<forall> a. withinPower a \<longrightarrow> \<not> equalReturn a"
  shows "performed response \<and> \<not> equalReturn response"
  using assms by blast

lemma demanding_exceptionless_uniformity_as_a_condition_of_natural_right_excludes_it_when_every_candidate_has_an_exception:
  fixes naturalRule :: "'r \<Rightarrow> bool"
    and validIn :: "'r \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "\<forall> r. naturalRule r \<longrightarrow> (\<forall> c. validIn r c)"
    "\<forall> r. \<exists> c. \<not> validIn r c"
  shows "\<forall> r. \<not> naturalRule r"
  using assms by blast

lemma one_unjust_human_decision_refutes_the_unrestricted_rule_that_willing_suffices_for_justice:
  fixes willed just :: "'a \<Rightarrow> bool"
    and unjustDecision :: "'a"
  assumes "willed unjustDecision \<and> \<not> just unjustDecision"
  shows "\<not> (\<forall> a. willed a \<longrightarrow> just a)"
  using assms by blast

lemma excluding_divine_law_from_both_classes_would_refute_the_proposed_exhaustion:
  fixes right natural positive :: "'r \<Rightarrow> bool"
    and divineLaw :: "'r"
  assumes "right divineLaw"
    "\<not> natural divineLaw \<and> \<not> positive divineLaw"
  shows "\<not> (\<forall> r. right r \<longrightarrow> natural r \<or> positive r)"
  using assms by blast

lemma the_ethics_distinguishes_natural_and_legally_determined_forms_of_political_justice:
  fixes politicallyJust natural legallyDetermined positive :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. politicallyJust r \<longrightarrow> natural r \<or> legallyDetermined r"
    "\<forall> r. legallyDetermined r \<longrightarrow> positive r"
  shows "\<forall> r. politicallyJust r \<longrightarrow> natural r \<or> positive r"
  using assms by blast

lemma an_exception_to_the_ordinary_return_of_a_deposit_can_be_judged_by_a_further_principle_of_justice:
  fixes deposit harmfulReturn dueReturn :: "'a \<Rightarrow> bool"
    and exceptional :: "'a"
  assumes "deposit exceptional"
    "harmfulReturn exceptional"
    "\<forall> x. harmfulReturn x \<longrightarrow> \<not> dueReturn x"
  shows "\<not> (\<forall> x. deposit x \<longrightarrow> dueReturn x)"
  using assms by (rule the_deposit_example_of_natural_law_supplies_a_case_outside_unrestricted_application_of_the_ordinary_rule)

lemma public_enactment_cannot_by_itself_make_a_rule_just_if_its_content_conflicts_with_natural_justice:
  fixes enacted violatesNaturalJustice just :: "'r \<Rightarrow> bool"
    and rule :: "'r"
  assumes "enacted rule"
    "violatesNaturalJustice rule"
    "\<forall> r. just r \<longrightarrow> \<not> violatesNaturalJustice r"
  shows "enacted rule \<and> \<not> just rule"
  using assms by blast

lemma divine_promulgation_can_make_an_independently_good_precept_known_and_can_institute_a_further_obligation:
  fixes promulgated antecedentlyDue dueByInstitution :: "'r \<Rightarrow> bool"
    and naturalPrecept institutedPrecept :: "'r"
  assumes "promulgated naturalPrecept \<and> antecedentlyDue naturalPrecept"
    "promulgated institutedPrecept \<and> dueByInstitution institutedPrecept"
    "\<not> antecedentlyDue institutedPrecept"
  shows "(\<exists> r. promulgated r \<and> antecedentlyDue r) \<and> (\<exists> r. promulgated r \<and> dueByInstitution r \<and> \<not> antecedentlyDue r)"
  using assms by blast

lemma the_jurists_account_of_a_common_usage_yields_naturality_under_the_objections_universal_agreement_rule:
  fixes usedAcrossPeoples natural :: "'r \<Rightarrow> bool"
    and rule :: "'r"
  assumes "usedAcrossPeoples rule"
    "\<forall> r. usedAcrossPeoples r \<longrightarrow> natural r"
  shows "natural rule"
  using assms by blast

lemma one_institution_assigned_to_both_nature_and_the_law_of_nations_does_not_establish_equality_of_the_whole_classes:
  fixes inLawOfNations calledNatural :: "'r \<Rightarrow> bool"
    and citedInstitution otherRule :: "'r"
  assumes "inLawOfNations citedInstitution \<and> calledNatural citedInstitution"
    "inLawOfNations otherRule \<and> \<not> calledNatural otherRule"
  shows "(\<exists> r. inLawOfNations r \<and> calledNatural r) \<and> \<not> (\<forall> r. inLawOfNations r \<longleftrightarrow> calledNatural r)"
  using assms by blast

lemma the_objection_from_no_universal_compact_depends_on_all_positive_right_requiring_one_such_compact:
  fixes natural positive universalCompact :: "'r \<Rightarrow> bool"
    and commonRule :: "'r"
  assumes "natural commonRule \<or> positive commonRule"
    "\<not> universalCompact commonRule"
    "\<forall> r. positive r \<longrightarrow> universalCompact r"
  shows "natural commonRule"
  using assms by blast

lemma isidores_three_headings_leave_natural_civil_and_national_usage_distinguishable_as_terms_of_his_classification:
  fixes position :: "'h \<Rightarrow> 'i"
    and natural nations :: "'h"
  assumes "position natural \<noteq> position nations"
  shows "natural \<noteq> nations"
  using assms by metis

lemma a_widespread_judgment_of_natural_reason_can_concern_consequences_that_are_not_fixed_by_a_thing_in_itself:
  fixes fitInItself fitByConsequence recognizedByReason :: "'a \<Rightarrow> bool"
    and fieldAllocation :: "'a"
  assumes "\<not> fitInItself fieldAllocation"
    "fitByConsequence fieldAllocation"
    "\<forall> a. fitByConsequence a \<longrightarrow> recognizedByReason a"
  shows "recognizedByReason fieldAllocation \<and> \<not> fitInItself fieldAllocation"
  using assms by (rule reason_can_recognize_a_fitting_arrangement_through_its_consequences)

lemma an_asserted_consequence_of_a_social_arrangement_does_not_establish_an_intrinsic_assignment_of_one_person_to_another:
  fixes allegedUtility intrinsicallyAssigned :: "'r \<Rightarrow> bool"
    and historicalRelation :: "'r"
  assumes "allegedUtility historicalRelation"
    "\<not> intrinsicallyAssigned historicalRelation"
  shows "\<not> (\<forall> r. allegedUtility r \<longrightarrow> intrinsicallyAssigned r)"
  using assms by blast

lemma an_equity_recognized_by_natural_reason_need_not_depend_on_a_special_enactment_by_all_peoples:
  fixes recognizedEquity needsUniversalEnactment :: "'r \<Rightarrow> bool"
    and commonRule :: "'r"
  assumes "recognizedEquity commonRule"
    "\<not> needsUniversalEnactment commonRule"
  shows "\<exists> r. recognizedEquity r \<and> \<not> needsUniversalEnactment r"
  using assms by blast

lemma ambroses_general_rule_to_give_each_person_what_is_due_does_not_yield_identical_dues_without_a_uniformity_assumption:
  fixes whatIsDue :: "'p \<Rightarrow> 'd"
    and participant :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "participant first \<and> participant second"
    "\<forall> x y. participant x \<longrightarrow> participant y \<longrightarrow> whatIsDue x = whatIsDue y"
  shows "whatIsDue first = whatIsDue second"
  using assms by blast

lemma law_ordered_to_civic_good_excludes_a_household_right_only_if_the_households_concerns_cannot_fall_under_civic_good:
  fixes civic household legallyRegulated :: "'r \<Rightarrow> bool"
    and relationship :: "'r"
  assumes "household relationship"
    "\<forall> r. household r \<longrightarrow> \<not> civic r"
    "\<forall> r. legallyRegulated r \<longrightarrow> civic r"
  shows "\<not> legallyRegulated relationship"
  using assms by blast

lemma analogous_differences_among_offices_would_extend_the_proposed_special_classification_if_every_difference_of_rank_were_sufficient:
  fixes office :: "'p \<Rightarrow> 'r"
    and kindOfRight :: "'p \<Rightarrow> 'r"
    and first second :: "'p"
  assumes "office first \<noteq> office second"
    "\<forall> x y. kindOfRight x = kindOfRight y \<longrightarrow> office x = office y"
  shows "kindOfRight first \<noteq> kindOfRight second"
  using assms by blast

lemma aristotles_political_and_domestic_terms_can_differ_with_the_relations_to_which_they_are_applied:
  fixes kindOfRight :: "'r \<Rightarrow> 'k"
    and domestic civic :: "'r"
  assumes "kindOfRight domestic \<noteq> kindOfRight civic"
  shows "domestic \<noteq> civic"
  using assms by metis

lemma giving_oneself_what_one_already_has_lacks_the_distinct_other_required_by_the_strict_relational_case:
  fixes strictJustice :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> x y. strictJustice x y \<longrightarrow> x \<noteq> y"
  shows "\<not> strictJustice person person"
  using assms by blast

lemma a_household_relation_does_not_erase_the_distinct_personhood_on_which_a_legal_duty_can_be_grounded:
  fixes inHousehold distinctPersons lawCanAddress :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and adult otherPerson :: "'p"
  assumes "inHousehold adult otherPerson"
    "distinctPersons adult otherPerson"
    "\<forall> x y. distinctPersons x y \<longrightarrow> lawCanAddress x y"
  shows "inHousehold adult otherPerson \<and> lawCanAddress adult otherPerson"
  using assms by blast

lemma a_difference_in_the_duties_of_two_civic_offices_is_compatible_with_both_holders_having_full_civic_right:
  fixes civicPerson :: "'p \<Rightarrow> bool"
    and officeDebt :: "'p \<Rightarrow> 'd"
    and magistrate priest :: "'p"
  assumes "civicPerson magistrate \<and> civicPerson priest"
    "officeDebt magistrate \<noteq> officeDebt priest"
  shows "civicPerson magistrate \<and> civicPerson priest \<and> magistrate \<noteq> priest"
  using assms by metis

end
