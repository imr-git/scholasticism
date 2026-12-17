theory Dispensation_Commutation_And_The_Office_Of_The_Steward_Disputed
  imports Publicity_Consecration_And_The_Extent_Of_Personal_Authority_Disputed
begin

lemma leviticus_prohibits_substituting_for_a_consecrated_offering_under_its_specified_conditions:
  fixes substitutable releasable :: "'v \<Rightarrow> bool"
    and consecrated :: "'v"
  assumes "\<not> substitutable consecrated"
    "\<forall> v. releasable v \<longrightarrow> substitutable v"
  shows "\<not> releasable consecrated"
  using assms by blast

lemma the_natural_law_objection_equates_qualifying_a_particular_application_with_suspending_the_general_precept:
  fixes individualRelease suspendsFidelity :: "'v \<Rightarrow> bool"
    and caseOfVow :: "'v"
  assumes "\<not> suspendsFidelity caseOfVow"
    "\<forall> v. individualRelease v \<longrightarrow> suspendsFidelity v"
  shows "\<not> individualRelease caseOfVow"
  using assms by blast

lemma the_objection_from_fidelity_requires_every_release_from_a_particular_work_to_remove_fidelity_to_god:
  fixes releaseFromWork dispensesWithFidelity :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<not> dispensesWithFidelity act"
    "\<forall> a. releaseFromWork a \<longrightarrow> dispensesWithFidelity a"
  shows "\<not> releaseFromWork act"
  using assms by blast

lemma the_analogy_with_public_law_applies_a_casewise_determination_to_a_personal_undertaking:
  fixes acceptsCasewiseDetermination :: "'r \<Rightarrow> bool"
    and generalLaw individualVow :: "'r"
  assumes "acceptsCasewiseDetermination generalLaw"
    "acceptsCasewiseDetermination generalLaw \<longrightarrow> acceptsCasewiseDetermination individualVow"
  shows "acceptsCasewiseDetermination individualVow"
  using assms by blast

lemma the_levitical_rule_distinguishes_a_consecrated_offering_from_one_that_may_be_redeemed:
  fixes pledged mayRedeem :: "'g \<Rightarrow> bool"
    and redeemableGood :: "'g"
  assumes "pledged redeemableGood"
    "mayRedeem redeemableGood"
  shows "\<not> (\<forall> g. pledged g \<longrightarrow> \<not> mayRedeem g)"
  using assms by blast

lemma removing_a_case_from_the_matter_of_a_vow_preserves_the_general_duty_to_perform_what_it_still_covers:
  fixes remainsWithinVow dueInFidelity :: "'a \<Rightarrow> bool"
    and unsuitableCase :: "'a"
  assumes "\<forall> a. remainsWithinVow a \<longrightarrow> dueInFidelity a"
    "\<not> remainsWithinVow unsuitableCase"
  shows "(\<forall> a. remainsWithinVow a \<longrightarrow> dueInFidelity a) \<and> \<not> (\<forall> a. remainsWithinVow a)"
  using assms by blast

lemma fidelity_does_not_impose_a_work_that_fails_the_conditions_of_fitting_vowed_matter:
  fixes fittingForVow dutyOfFidelity :: "'a \<Rightarrow> bool"
    and unsuitable :: "'a"
  assumes "\<not> fittingForVow unsuitable"
    "\<forall> a. dutyOfFidelity a \<longrightarrow> fittingForVow a"
  shows "\<not> dutyOfFidelity unsuitable"
  using assms by blast

lemma the_peace_objection_construes_an_expected_public_benefit_as_a_warrant_for_releasing_a_solemn_obligation:
  fixes wouldAdvancePublicPeace warrantForRelease :: "'v \<Rightarrow> bool"
    and proposedChange :: "'v"
  assumes "wouldAdvancePublicPeace proposedChange"
    "\<forall> v. wouldAdvancePublicPeace v \<longrightarrow> warrantForRelease v"
  shows "warrantForRelease proposedChange"
  using assms by blast

lemma the_comparison_of_religion_and_chastity_determines_dispensability_only_if_the_virtues_rank_is_its_measure:
  fixes lessExalted :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and dispensable :: "'v \<Rightarrow> bool"
    and apparentChastityVow worshipVow :: "'v"
  assumes "lessExalted apparentChastityVow worshipVow"
    "dispensable worshipVow"
    "\<forall> x y. lessExalted x y \<longrightarrow> dispensable y \<longrightarrow> dispensable x"
  shows "dispensable apparentChastityVow"
  using assms by blast

lemma the_objection_from_abstinence_requires_the_same_ground_of_harm_in_the_case_under_comparison:
  fixes threatensPersonalWellbeing allowsRelease :: "'a \<Rightarrow> bool"
    and abstinence continence :: "'a"
  assumes "threatensPersonalWellbeing abstinence"
    "threatensPersonalWellbeing abstinence \<longrightarrow> threatensPersonalWellbeing continence"
    "\<forall> a. threatensPersonalWellbeing a \<longrightarrow> allowsRelease a"
  shows "allowsRelease continence"
  using assms by blast

lemma the_episcopal_example_has_force_only_if_the_professed_bishops_relation_to_property_is_private_ownership:
  fixes administersChurchGoods ownsPersonally releasedFromPoverty :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "administersChurchGoods bishop"
    "\<forall> p. administersChurchGoods p \<longrightarrow> ownsPersonally p"
    "\<forall> p. ownsPersonally p \<longrightarrow> releasedFromPoverty p"
  shows "releasedFromPoverty bishop"
  using assms by blast

lemma sirachs_comparison_of_value_is_invoked_about_the_continent_soul:
  fixes bodilyGood comparableInValue :: "'g \<Rightarrow> bool"
    and particularGood :: "'g"
  assumes "bodilyGood particularGood"
    "\<forall> g. bodilyGood g \<longrightarrow> \<not> comparableInValue g"
  shows "\<not> comparableInValue particularGood"
  using assms by blast

lemma the_decretal_cited_in_the_second_contrary_makes_chastity_an_essential_condition_of_the_monastic_rule:
  fixes retainsReligiousState retainsContinenceDuty :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. retainsReligiousState p \<longrightarrow> retainsContinenceDuty p"
  shows "\<not> (\<exists> p. retainsReligiousState p \<and> \<not> retainsContinenceDuty p)"
  using assms by (rule a_dispensation_cannot_remove_an_essential_condition_while_preserving_the_state)

lemma the_reply_limits_the_available_means_to_a_public_end_by_the_prior_consecration:
  fixes goodPoliticalAim conflictsWithConsecration permittedMeans :: "'a \<Rightarrow> bool"
    and proposal :: "'a"
  assumes "goodPoliticalAim proposal"
    "conflictsWithConsecration proposal"
    "\<forall> a. conflictsWithConsecration a \<longrightarrow> \<not> permittedMeans a"
  shows "goodPoliticalAim proposal \<and> \<not> permittedMeans proposal"
  using assms by blast

lemma temporal_continence_and_continence_annexed_to_profession_enter_the_argument_under_different_descriptions:
  fixes hasContinenceAsMatter dispensable :: "'v \<Rightarrow> bool"
    and temporary solemn :: "'v"
  assumes "hasContinenceAsMatter temporary"
    "hasContinenceAsMatter solemn"
    "dispensable temporary"
    "\<not> dispensable solemn"
  shows "\<exists> x y. hasContinenceAsMatter x \<and> hasContinenceAsMatter y \<and> dispensable x \<and> \<not> dispensable y"
  using assms by blast

lemma the_reply_about_personal_need_distinguishes_preservation_of_an_individual_from_continuation_of_a_species:
  fixes immediateEnd :: "'a \<Rightarrow> 'g"
    and nourishment reproduction :: "'a"
    and individualMaintenance speciesContinuity :: "'g"
  assumes "immediateEnd nourishment = individualMaintenance"
    "immediateEnd reproduction = speciesContinuity"
    "individualMaintenance \<noteq> speciesContinuity"
  shows "immediateEnd nourishment \<noteq> immediateEnd reproduction"
  using assms by metis

lemma administration_of_common_goods_is_compatible_with_the_absence_of_private_ownership:
  fixes administers ownsPrivately :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and bishop :: "'p"
    and churchGoods :: "'g"
  assumes "administers bishop churchGoods"
    "\<not> ownsPrivately bishop churchGoods"
  shows "\<not> (\<forall> p g. administers p g \<longrightarrow> ownsPrivately p g)"
  using assms by blast

lemma the_reply_to_sirach_restricts_the_comparison_to_bodily_goods_in_relation_to_the_continent_soul:
  fixes bodily rankedBelowContinence :: "'g \<Rightarrow> bool"
    and bodilyGood :: "'g"
  assumes "bodily bodilyGood"
    "\<forall> g. bodily g \<longrightarrow> rankedBelowContinence g"
  shows "\<exists> g. bodily g \<and> rankedBelowContinence g"
  using assms by blast

lemma the_objection_from_profession_infers_a_general_power_of_private_release_from_a_specific_change_of_state:
  fixes supersededByProfession privatelyReleasable :: "'v \<Rightarrow> bool"
    and earlierUndertaking :: "'v"
  assumes "supersededByProfession earlierUndertaking"
    "\<forall> v. supersededByProfession v \<longrightarrow> privatelyReleasable v"
  shows "privatelyReleasable earlierUndertaking"
  using assms by blast

lemma the_objection_from_a_correct_private_judgment_equates_being_right_with_holding_the_relevant_office:
  fixes judgesCorrectly representsRecipient :: "'p \<Rightarrow> bool"
    and privatePerson :: "'p"
  assumes "judgesCorrectly privatePerson"
    "\<not> representsRecipient privatePerson"
  shows "\<not> (\<forall> p. judgesCorrectly p \<longrightarrow> representsRecipient p)"
  using assms by blast

lemma the_objection_from_unequal_jurisdiction_assumes_that_holding_office_grants_identical_scope_to_all:
  fixes mayDispense :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and lowerPrelate :: "'p"
    and ordinary reservedVow :: "'v"
  assumes "mayDispense lowerPrelate ordinary"
    "\<not> mayDispense lowerPrelate reservedVow"
  shows "(\<exists> v. mayDispense lowerPrelate v) \<and> \<not> (\<forall> v. mayDispense lowerPrelate v)"
  using assms by blast

lemma the_analogy_with_legal_dispensation_uses_authority_over_a_case_as_its_middle_term:
  fixes grantsDispensation authorizedToDetermine representsRecipient :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. grantsDispensation p \<longrightarrow> authorizedToDetermine p"
    "\<forall> p. authorizedToDetermine p \<longrightarrow> representsRecipient p"
  shows "\<forall> p. grantsDispensation p \<longrightarrow> representsRecipient p"
  using assms by (rule dispensation_requires_authority_to_decide_for_the_recipient)

lemma a_particular_period_of_service_and_the_dedication_of_a_whole_life_are_different_scopes_of_commitment:
  fixes inParticularService inWholeDedication :: "'a \<Rightarrow> bool"
    and otherWork :: "'a"
  assumes "\<forall> a. inParticularService a \<longrightarrow> inWholeDedication a"
    "inWholeDedication otherWork"
    "\<not> inParticularService otherWork"
  shows "(\<forall> a. inParticularService a \<longrightarrow> inWholeDedication a) \<and> \<not> (\<forall> a. inWholeDedication a \<longrightarrow> inParticularService a)"
  using assms by blast

lemma a_prelates_authority_as_steward_cannot_supply_unlimited_permission_independent_of_the_good_of_the_case:
  fixes manifestlyContrary servesEdification authorizedByStewardship :: "'a \<Rightarrow> bool"
    and decree :: "'a"
  assumes "manifestlyContrary decree"
    "\<forall> a. manifestlyContrary a \<longrightarrow> \<not> servesEdification a"
    "\<forall> a. authorizedByStewardship a \<longrightarrow> servesEdification a"
  shows "\<not> authorizedByStewardship decree"
  using assms by blast

lemma delegated_authority_for_ordinary_vows_can_be_wider_in_one_office_than_in_another:
  fixes withinCompetence :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and ordinaryPrelate superior :: "'p"
    and reservedVow ordinaryVow :: "'v"
  assumes "withinCompetence ordinaryPrelate ordinaryVow"
    "\<not> withinCompetence ordinaryPrelate reservedVow"
    "withinCompetence superior reservedVow"
  shows "(\<exists> v. withinCompetence ordinaryPrelate v) \<and> (\<exists> v. withinCompetence superior v \<and> \<not> withinCompetence ordinaryPrelate v)"
  using assms by blast

end
