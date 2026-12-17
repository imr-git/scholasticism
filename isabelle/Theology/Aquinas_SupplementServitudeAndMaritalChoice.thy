theory Aquinas_SupplementServitudeAndMaritalChoice
  imports Aquinas_SupplementErrorAndIdentity
begin

lemma a_marriage_between_enslaved_persons_disproves_status_as_an_unconditional_bar:
  fixes pair :: "'e"
    and includesEnslavedPerson validMarriage :: "'e \<Rightarrow> bool"
  assumes "includesEnslavedPerson pair \<and> validMarriage pair"
  shows "\<not> ((\<forall> x. includesEnslavedPerson x \<longrightarrow> \<not> validMarriage x))"
  using assms by blast

lemma the_argument_from_natural_freedom_needs_a_principle_excluding_every_obstacle_contrary_to_natures_primary_intention:
  fixes servitude :: "'e"
    and contraryToPrimaryNature obstructsNaturalGood :: "'e \<Rightarrow> bool"
  assumes "contraryToPrimaryNature servitude"
      "(\<forall> x. contraryToPrimaryNature x \<longrightarrow> \<not> obstructsNaturalGood x)"
  shows "\<not> obstructsNaturalGood servitude"
  using assms by blast

lemma denial_of_a_natural_basis_excludes_a_positive_rule_only_if_specification_must_reproduce_a_preexisting_determinate_rule:
  fixes servitudeRule :: "'e"
    and naturallySpecified positivelySpecified recognizedBar :: "'e \<Rightarrow> bool"
  assumes "\<not> naturallySpecified servitudeRule"
      "(\<forall> x. positivelySpecified x \<longrightarrow> naturallySpecified x)"
      "(\<forall> x. recognizedBar x \<longrightarrow> naturallySpecified x \<or> positivelySpecified x)"
  shows "\<not> recognizedBar servitudeRule"
  using assms by blast

lemma an_impediment_affected_by_disclosure_is_unlike_an_impediment_that_operates_independently_of_both_parties_knowledge:
  fixes servitude kinship :: "'e"
    and barsWhenKnown barsWhenUnknown :: "'e \<Rightarrow> bool"
  assumes "\<not> barsWhenKnown servitude \<and> barsWhenUnknown servitude"
      "barsWhenKnown kinship"
  shows "\<not> ((\<forall> x. barsWhenUnknown x \<longrightarrow> barsWhenKnown x)) \<and> barsWhenKnown kinship"
  using assms by blast

lemma a_mistake_in_either_direction_has_equal_effect_only_if_the_underlying_capacity_is_symmetric:
  fixes unknownFreedom unknownServitude :: "'e"
    and isStatusMistake bars :: "'e \<Rightarrow> bool"
  assumes "isStatusMistake unknownFreedom \<and> isStatusMistake unknownServitude"
      "\<not> bars unknownFreedom"
      "(\<forall> x y. isStatusMistake x \<longrightarrow> isStatusMistake y \<longrightarrow> (bars x \<longleftrightarrow> bars y))"
  shows "\<not> bars unknownServitude"
  using assms by blast

lemma greater_burden_would_imply_greater_legal_force_only_if_the_impediment_were_measured_by_the_weight_of_secondary_effects:
  fixes illness servitude :: "'e"
    and hardship :: "'e \<Rightarrow> nat"
    and bars :: "'e \<Rightarrow> bool"
  assumes "hardship servitude < hardship illness"
      "\<not> bars illness"
      "(\<forall> x y. hardship x < hardship y \<longrightarrow> bars x \<longrightarrow> bars y)"
  shows "\<not> bars servitude"
  using assms by blast

lemma the_decretal_assigns_this_effect_to_a_mistake_of_condition_at_the_time_of_contract:
  fixes caseAtIssue :: "'e"
    and mistakenCondition preventsContract defeatsApparentBond :: "'e \<Rightarrow> bool"
  assumes "mistakenCondition caseAtIssue"
      "(\<forall> x. mistakenCondition x \<longrightarrow> preventsContract x \<and> defeatsApparentBond x)"
  shows "preventsContract caseAtIssue \<and> defeatsApparentBond caseAtIssue"
  using assms by blast

lemma the_contrary_moves_from_marriages_intrinsic_good_and_servitudes_disvalue_to_an_opposition_relevant_to_contracting:
  fixes marriage servitude :: "'e"
    and intrinsicallyDesired intrinsicallyAvoided opposedToContract :: "'e \<Rightarrow> bool"
  assumes "intrinsicallyDesired marriage"
      "intrinsicallyAvoided servitude"
      "intrinsicallyDesired marriage \<longrightarrow> intrinsicallyAvoided servitude \<longrightarrow> opposedToContract servitude"
  shows "opposedToContract servitude"
  using assms by blast

definition barred_by_mistake_of_servile_condition :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "barred_by_mistake_of_servile_condition otherEnslaved selfFree statusKnown \<longleftrightarrow>
   otherEnslaved \<and> selfFree \<and> \<not> statusKnown"

lemma the_authors_error_of_servile_condition_requires_an_uninformed_free_spouse_and_an_actual_restriction:
  "barred_by_mistake_of_servile_condition otherEnslaved selfFree statusKnown \<longleftrightarrow>
    otherEnslaved \<and> selfFree \<and> \<not> statusKnown"
  unfolding barred_by_mistake_of_servile_condition_def by simp

lemma opposition_to_a_primary_end_can_coexist_with_an_effect_under_conditions_of_loss:
  fixes caseAtIssue :: "'e"
    and againstPrimaryEnd followsUnderLoss obstructsAnotherGood :: "'e \<Rightarrow> bool"
  assumes "againstPrimaryEnd caseAtIssue \<and> followsUnderLoss caseAtIssue"
      "(\<forall> x. followsUnderLoss x \<longrightarrow> obstructsAnotherGood x)"
  shows "againstPrimaryEnd caseAtIssue \<and> obstructsAnotherGood caseAtIssue"
  using assms by blast

lemma a_general_rule_against_punishment_without_fault_can_be_distinguished_from_a_particular_penalty_fixed_by_positive_law:
  fixes statusPenalty :: "'e"
    and norm :: "'f"
    and specifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and determinedByNature determinedByLaw :: "'e \<Rightarrow> bool"
  assumes "specifies statusPenalty norm \<and> determinedByLaw statusPenalty"
      "\<not> determinedByNature statusPenalty"
  shows "((\<exists> x. specifies x norm \<and> determinedByLaw x \<and> \<not> determinedByNature x))"
  using assms by blast

lemma a_waivable_claim_can_respond_to_disclosure_differently_from_a_prohibition_set_by_law:
  fixes legalBar waivableGround :: "'e"
    and barsWhenKnown barsWhenUnknown :: "'e \<Rightarrow> bool"
  assumes "barsWhenKnown legalBar \<and> barsWhenUnknown legalBar"
      "\<not> barsWhenKnown waivableGround \<and> barsWhenUnknown waivableGround"
  shows "(\<exists> x y. barsWhenUnknown x \<and> barsWhenUnknown y \<and> barsWhenKnown x \<and> \<not> barsWhenKnown y)"
  using assms by blast

lemma mistaking_a_free_person_for_an_enslaved_one_introduces_no_actual_lack_of_available_power_on_the_ground_discussed:
  fixes other :: "'e"
    and free restrictsAvailablePower barsForRestrictedPower :: "'e \<Rightarrow> bool"
  assumes "free other"
      "(\<forall> x. free x \<longrightarrow> \<not> restrictsAvailablePower x)"
      "(\<forall> x. barsForRestrictedPower x \<longrightarrow> restrictsAvailablePower x)"
  shows "\<not> barsForRestrictedPower other"
  using assms by blast

lemma a_burden_on_secondary_effects_can_exist_without_impairing_the_primary_capacity_used_in_this_historical_test:
  fixes illness :: "'e"
    and burdensSecondaryEffects impairsPrimaryAct barsByPrimaryAct :: "'e \<Rightarrow> bool"
  assumes "burdensSecondaryEffects illness \<and> \<not> impairsPrimaryAct illness"
      "(\<forall> x. barsByPrimaryAct x \<longrightarrow> impairsPrimaryAct x)"
  shows "burdensSecondaryEffects illness \<and> \<not> barsByPrimaryAct illness"
  using assms by blast

lemma an_enslavers_permission_would_be_necessary_if_the_relevant_personal_capacity_were_wholly_anothers_property:
  fixes person :: "'e"
    and whollyControlled needsEnslaversConsent :: "'e \<Rightarrow> bool"
  assumes "whollyControlled person"
      "(\<forall> x. whollyControlled x \<longrightarrow> needsEnslaversConsent x)"
  shows "needsEnslaversConsent person"
  using assms by blast

lemma a_command_to_abstain_would_bind_only_if_it_fell_within_the_commands_to_which_obedience_is_owed:
  fixes prohibition :: "'e"
    and withinAuthority mustObey :: "'e \<Rightarrow> bool"
  assumes "withinAuthority prohibition"
      "(\<forall> x. withinAuthority x \<longrightarrow> mustObey x)"
  shows "mustObey prohibition"
  using assms by blast

lemma two_simultaneous_demands_that_cannot_both_be_met_do_not_establish_which_one_has_priority_without_a_further_priority_rule:
  fixes moment :: "'e"
    and bothDemanded canDoBoth mustDeclineNewObligation :: "'e \<Rightarrow> bool"
  assumes "bothDemanded moment \<and> \<not> canDoBoth moment"
      "(\<forall> t. bothDemanded t \<longrightarrow> \<not> canDoBoth t \<longrightarrow> mustDeclineNewObligation t)"
  shows "mustDeclineNewObligation moment"
  using assms by blast

lemma forced_geographical_separation_would_establish_dissolution_only_if_an_obstacle_to_cohabitation_necessarily_ended_the_bond:
  fixes household :: "'e"
    and cannotFollow bondDissolved :: "'e \<Rightarrow> bool"
  assumes "cannotFollow household"
      "(\<forall> x. cannotFollow x \<longrightarrow> bondDissolved x)"
  shows "bondDissolved household"
  using assms by blast

lemma the_requirement_of_permission_for_religious_office_transfers_only_if_it_tracks_the_rank_of_the_good_alone:
  fixes religiousOffice marriage :: "'e"
    and rank :: "'e \<Rightarrow> nat"
    and requiresPermission :: "'e \<Rightarrow> bool"
  assumes "rank marriage < rank religiousOffice"
      "requiresPermission religiousOffice"
      "(\<forall> x y. rank x < rank y \<longrightarrow> requiresPermission y \<longrightarrow> requiresPermission x)"
  shows "requiresPermission marriage"
  using assms by blast

lemma under_the_galatians_reading_servile_and_free_status_do_not_differentiate_the_liberty_to_marry_in_christ:
  fixes freePerson enslavedPerson :: "'e"
    and inChrist freeToMarry :: "'e \<Rightarrow> bool"
  assumes "inChrist freePerson \<and> inChrist enslavedPerson"
      "(\<forall> x y. inChrist x \<longrightarrow> inChrist y \<longrightarrow> (freeToMarry x \<longleftrightarrow> freeToMarry y))"
      "freeToMarry freePerson"
  shows "freeToMarry enslavedPerson"
  using assms by blast

lemma a_positive_rule_cannot_cancel_a_liberty_reserved_by_natural_or_divine_law_under_the_hierarchy_asserted_here:
  fixes marriage :: "'e"
    and reservedByHigherLaw canceledByPositiveLaw :: "'e \<Rightarrow> bool"
  assumes "reservedByHigherLaw marriage"
      "(\<forall> x. reservedByHigherLaw x \<longrightarrow> \<not> canceledByPositiveLaw x)"
  shows "\<not> canceledByPositiveLaw marriage"
  using assms by blast

lemma equality_respecting_natural_acts_can_limit_control_over_other_work_in_the_historical_system:
  fixes marriage otherWork :: "'e"
    and concernsNature withinMastersControl :: "'e \<Rightarrow> bool"
  assumes "concernsNature marriage"
      "(\<forall> x. concernsNature x \<longrightarrow> \<not> withinMastersControl x)"
      "withinMastersControl otherWork"
  shows "\<not> withinMastersControl marriage \<and> withinMastersControl otherWork"
  using assms by blast

lemma a_prohibition_outside_the_enslavers_lawful_power_does_not_create_an_obligation_to_abstain:
  fixes command :: "'e"
    and lawful binding :: "'e \<Rightarrow> bool"
  assumes "\<not> lawful command"
      "(\<forall> x. binding x \<longrightarrow> lawful x)"
  shows "\<not> binding command"
  using assms by blast

lemma consent_to_the_marriage_can_change_the_initial_priority_rule_without_settling_every_particular_conflict:
  fixes permitted unapproved :: "'e"
    and permission incompatible spouseInitiallyPrior serviceInitiallyPrior :: "'e \<Rightarrow> bool"
  assumes "permission permitted \<and> \<not> permission unapproved"
      "incompatible permitted \<and> incompatible unapproved"
      "(\<forall> x. permission x \<longrightarrow> incompatible x \<longrightarrow> spouseInitiallyPrior x)"
      "(\<forall> x. \<not> permission x \<longrightarrow> incompatible x \<longrightarrow> serviceInitiallyPrior x)"
  shows "spouseInitiallyPrior permitted \<and> serviceInitiallyPrior unapproved"
  using assms by blast

lemma the_power_of_sale_recounted_by_the_text_is_constrained_by_the_hardship_imposed_on_a_marriage:
  fixes proposedTransfer alternative :: "'e"
    and worsensMarriage fairPrice permitted :: "'e \<Rightarrow> bool"
  assumes "worsensMarriage proposedTransfer"
      "fairPrice alternative \<and> \<not> worsensMarriage alternative"
      "(\<forall> x. worsensMarriage x \<longrightarrow> \<not> permitted x)"
  shows "\<not> permitted proposedTransfer \<and> ((\<exists> x. fairPrice x \<and> \<not> worsensMarriage x))"
  using assms by blast

lemma permanent_official_service_and_occasional_natural_obligations_do_not_have_the_same_pattern_of_demands:
  fixes profession marriage :: "'e"
    and demandsAllTime pertainsToNaturalActs :: "'e \<Rightarrow> bool"
  assumes "demandsAllTime profession \<and> \<not> pertainsToNaturalActs profession"
      "\<not> demandsAllTime marriage \<and> pertainsToNaturalActs marriage"
  shows "((\<exists> x. demandsAllTime x \<and> \<not> pertainsToNaturalActs x)) \<and> ((\<exists> x. \<not> demandsAllTime x \<and> pertainsToNaturalActs x))"
  using assms by blast

end
