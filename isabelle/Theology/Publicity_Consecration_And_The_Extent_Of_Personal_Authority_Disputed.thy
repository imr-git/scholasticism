theory Publicity_Consecration_And_The_Extent_Of_Personal_Authority_Disputed
  imports Free_Commitment_And_The_Good_Promised_Disputed
begin

lemma the_public_ceremony_objection_requires_a_gesture_seen_by_people_to_have_no_divine_reference:
  fixes publiclyWitnessed directedToGod solemnizesVow :: "'a \<Rightarrow> bool"
    and rite :: "'a"
  assumes "publiclyWitnessed rite"
    "\<forall> a. publiclyWitnessed a \<longrightarrow> \<not> directedToGod a"
    "\<forall> a. solemnizesVow a \<longrightarrow> directedToGod a"
  shows "\<not> solemnizesVow rite"
  using assms by blast

lemma a_pilgrimage_vow_shows_why_solemnization_cannot_be_necessary_for_every_valid_vow:
  fixes vow entersState :: "'a \<Rightarrow> bool"
    and pilgrimage :: "'a"
  assumes "vow pilgrimage"
    "\<not> entersState pilgrimage"
  shows "\<not> (\<forall> a. vow a \<longrightarrow> entersState a)"
  using assms by blast

lemma a_publicly_made_particular_vow_tests_the_proposed_identity_of_publicity_and_solemnity:
  fixes publicVow ordinationOrProfession :: "'a \<Rightarrow> bool"
    and particularVow :: "'a"
  assumes "publicVow particularVow"
    "\<not> ordinationOrProfession particularVow"
  shows "\<not> (\<forall> a. publicVow a \<longrightarrow> ordinationOrProfession a)"
  using assms by blast

lemma the_contrary_uses_a_specific_historical_effect_on_marriage_as_a_mark_of_solemn_vows:
  fixes hasSpecifiedMaritalEffect solemn :: "'a \<Rightarrow> bool"
    and profession :: "'a"
  assumes "hasSpecifiedMaritalEffect profession"
    "\<forall> a. hasSpecifiedMaritalEffect a \<longrightarrow> solemn a"
  shows "solemn profession"
  using assms by blast

lemma numbers_can_ascribe_a_blessing_to_god_while_assigning_its_ministration_to_a_human_being:
  fixes minister authorOfBlessing :: "'a \<Rightarrow> 'p"
    and rite :: "'a"
    and officiant god :: "'p"
  assumes "minister rite = officiant"
    "authorOfBlessing rite = god"
    "officiant \<noteq> god"
  shows "minister rite \<noteq> authorOfBlessing rite"
  using assms by metis

lemma particular_works_can_be_included_in_a_state_of_life_without_each_work_itself_installing_a_new_state:
  fixes includedInState assumesWholeState solemnUnderThisRite :: "'a \<Rightarrow> bool"
    and pilgrimage :: "'a"
  assumes "includedInState pilgrimage"
    "\<not> assumesWholeState pilgrimage"
    "\<forall> a. solemnUnderThisRite a \<longrightarrow> assumesWholeState a"
  shows "includedInState pilgrimage \<and> \<not> solemnUnderThisRite pilgrimage"
  using assms by blast

lemma an_open_promise_and_a_consecration_before_few_witnesses_separate_two_kinds_of_solemnity:
  fixes widelyWitnessed spirituallySolemn :: "'a \<Rightarrow> bool"
    and openPromise quietProfession :: "'a"
  assumes "widelyWitnessed openPromise"
    "\<not> spirituallySolemn openPromise"
    "spirituallySolemn quietProfession"
    "\<not> widelyWitnessed quietProfession"
  shows "\<not> (\<forall> a. widelyWitnessed a \<longrightarrow> spirituallySolemn a) \<and> \<not> (\<forall> a. spirituallySolemn a \<longrightarrow> widelyWitnessed a)"
  using assms by blast

lemma ranking_a_divine_promise_above_a_human_claim_does_not_itself_assign_power_over_the_matter_promised:
  fixes vowedToGod availableToVower :: "'a \<Rightarrow> bool"
    and matter :: "'a"
  assumes "vowedToGod matter"
    "\<forall> a. vowedToGod a \<longrightarrow> availableToVower a"
  shows "availableToVower matter"
  using assms by blast

lemma a_permitted_personal_profession_challenges_an_unrestricted_rule_from_household_dependency:
  fixes underHouseholdAuthority mayProfess :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "underHouseholdAuthority person"
    "mayProfess person"
  shows "\<not> (\<forall> p. underHouseholdAuthority p \<longrightarrow> \<not> mayProfess p)"
  using assms by blast

lemma an_action_permitted_when_free_from_another_task_need_not_be_available_for_an_unconditional_future_promise:
  fixes freeToPray :: "'t \<Rightarrow> bool"
    and freeInterval assignedDuty :: "'t"
  assumes "freeToPray freeInterval"
    "\<not> freeToPray assignedDuty"
  shows "(\<exists> t. freeToPray t) \<and> \<not> (\<forall> t. freeToPray t)"
  using assms by blast

lemma the_absence_of_a_prohibition_does_not_by_itself_establish_firm_unconditional_obligation:
  fixes permissiblePromise firmlyBinds :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "permissiblePromise undertaking"
    "\<forall> a. permissiblePromise a \<longrightarrow> firmlyBinds a"
  shows "firmlyBinds undertaking"
  using assms by blast

lemma the_contrary_applies_the_consent_requirement_in_numbers_within_the_household_status_the_text_describes:
  fixes withinHistoricalAuthority consentGiven firmlyBinding :: "'a \<Rightarrow> bool"
    and proposedVow :: "'a"
  assumes "withinHistoricalAuthority proposedVow"
    "\<not> consentGiven proposedVow"
    "\<forall> a. withinHistoricalAuthority a \<longrightarrow> firmlyBinding a \<longrightarrow> consentGiven a"
  shows "\<not> firmlyBinding proposedVow"
  using assms by blast

lemma a_promise_cannot_firmly_bind_another_persons_goods_or_powers_without_the_requisite_consent:
  fixes underAnother hasConsent inOwnPower firmlyBound :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "underAnother act"
    "\<not> hasConsent act"
    "\<forall> a. underAnother a \<longrightarrow> inOwnPower a \<longrightarrow> hasConsent a"
    "\<forall> a. firmlyBound a \<longrightarrow> inOwnPower a"
  shows "\<not> firmlyBound act"
  using assms by (rule a_vow_requires_control_over_what_it_binds)

lemma authority_over_personal_choices_and_authority_over_household_property_can_have_different_ranges:
  fixes controlsPersonalChoice controlsHouseholdEstate :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "controlsPersonalChoice person"
    "\<not> controlsHouseholdEstate person"
  shows "\<not> (\<forall> p. controlsPersonalChoice p \<longrightarrow> controlsHouseholdEstate p)"
  using assms by blast

lemma freedom_from_an_assignment_now_does_not_remove_a_superiors_future_claim_under_a_professed_rule:
  fixes availableForPrivateAct mayBeAssignedElsewhere :: "'t \<Rightarrow> bool"
    and now later :: "'t"
  assumes "availableForPrivateAct now"
    "mayBeAssignedElsewhere later"
    "\<forall> t. mayBeAssignedElsewhere t \<longrightarrow> \<not> availableForPrivateAct t"
  shows "availableForPrivateAct now \<and> \<not> (\<forall> t. availableForPrivateAct t)"
  using assms by blast

lemma a_promise_made_subject_to_consent_can_be_permissible_before_it_is_firm:
  fixes conditionallyPermitted consentGiven firm :: "'a \<Rightarrow> bool"
    and promise :: "'a"
  assumes "conditionallyPermitted promise"
    "\<not> consentGiven promise"
    "\<forall> a. firm a \<longrightarrow> consentGiven a"
  shows "conditionallyPermitted promise \<and> \<not> firm promise"
  using assms by blast

lemma lack_of_deliberative_capacity_at_the_time_of_a_promise_blocks_the_proposed_obligation:
  fixes deliberates canBindByVow :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> deliberates person"
    "\<forall> p. canBindByVow p \<longrightarrow> deliberates p"
  shows "\<not> canBindByVow person"
  using assms by blast

lemma the_revocation_objection_treats_any_capacity_for_revocation_as_inconsistent_with_initial_validity:
  fixes revocable properlyMade :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "revocable undertaking"
    "\<forall> a. properlyMade a \<longrightarrow> \<not> revocable a"
  shows "\<not> properlyMade undertaking"
  using assms by blast

lemma the_probation_objection_extends_a_condition_of_solemn_profession_to_every_simple_vow:
  fixes afterProbation permittedSimpleVow :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "\<not> afterProbation undertaking"
    "\<forall> a. permittedSimpleVow a \<longrightarrow> afterProbation a"
  shows "\<not> permittedSimpleVow undertaking"
  using assms by blast

lemma a_recognized_unrevoked_vow_limits_the_claim_that_every_such_undertaking_is_void_from_the_outset:
  fixes undertakingByMinor effectiveWhenUnrevoked :: "'a \<Rightarrow> bool"
    and citedCase :: "'a"
  assumes "undertakingByMinor citedCase"
    "effectiveWhenUnrevoked citedCase"
  shows "\<not> (\<forall> a. undertakingByMinor a \<longrightarrow> \<not> effectiveWhenUnrevoked a)"
  using assms by blast

lemma the_argument_from_incapacity_reaches_those_who_actually_lack_use_of_reason:
  fixes child canDeliberate :: "'p \<Rightarrow> bool"
    and exceptional :: "'p"
  assumes "child exceptional"
    "canDeliberate exceptional"
  shows "\<not> (\<forall> p. child p \<longrightarrow> \<not> canDeliberate p)"
  using assms by blast

lemma the_condition_of_nonrevocation_distinguishes_validity_subject_to_review_from_irrevocability:
  fixes conditionallyMade remainsUnrevoked effective :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "conditionallyMade undertaking"
    "remainsUnrevoked undertaking"
    "\<forall> a. conditionallyMade a \<longrightarrow> remainsUnrevoked a \<longrightarrow> effective a"
  shows "effective undertaking"
  using assms by blast

lemma a_probation_rule_for_solemn_profession_does_not_by_itself_govern_a_simple_undertaking:
  fixes solemnProfession governedByProbationRule :: "'a \<Rightarrow> bool"
    and simpleVow :: "'a"
  assumes "\<not> solemnProfession simpleVow"
    "\<forall> a. governedByProbationRule a \<longrightarrow> solemnProfession a"
  shows "\<not> governedByProbationRule simpleVow"
  using assms by blast

end
