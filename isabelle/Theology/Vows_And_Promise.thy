theory Vows_And_Promise
  imports Tithes_And_Support
begin

lemma a_vow_implies_purpose_and_prior_deliberation:
  fixes vow promise purpose deliberated :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. vow a \<longrightarrow> promise a"
    "\<forall> a. promise a \<longrightarrow> purpose a"
    "\<forall> a. purpose a \<longrightarrow> deliberated a"
  shows "\<forall> a. vow a \<longrightarrow> promise a \<and> purpose a \<and> deliberated a"
  using assms by blast

lemma an_unavoidable_event_is_outside_the_subject_of_a_vow:
  fixes fitMatter voluntary unavoidable :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fitMatter a \<longrightarrow> voluntary a"
    "\<forall> a. unavoidable a \<longrightarrow> \<not> voluntary a"
  shows "\<forall> a. unavoidable a \<longrightarrow> \<not> fitMatter a"
  using assms by blast

lemma fidelity_requires_fulfillment_of_a_vow_made_to_god:
  fixes vowedToGod dueInFidelity kept :: "'a \<Rightarrow> bool"
    and commitment :: "'a"
  assumes "vowedToGod commitment"
    "\<forall> a. vowedToGod a \<longrightarrow> dueInFidelity a"
    "\<forall> a. dueInFidelity a \<longrightarrow> kept a"
  shows "kept commitment"
  using assms by blast

lemma a_vow_can_benefit_the_promiser_without_informing_its_recipient:
  fixes steadiesWill benefitsVower informsGod :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "steadiesWill vow"
    "\<forall> a. steadiesWill a \<longrightarrow> benefitsVower a"
    "\<not> informsGod vow"
  shows "\<exists> a. benefitsVower a \<and> \<not> informsGod a"
  using assms by blast

lemma vowing_refers_a_promised_work_to_divine_service:
  fixes promisedToGod orderedToDivineService actOfReligion :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "promisedToGod vow"
    "\<forall> a. promisedToGod a \<longrightarrow> orderedToDivineService a"
    "\<forall> a. orderedToDivineService a \<longrightarrow> actOfReligion a"
  shows "actOfReligion vow"
  using assms by blast

datatype dedicated_item = Present_Deed | Future_Choice

definition dedicated_by_performance :: "dedicated_item \<Rightarrow> bool" where
  "dedicated_by_performance d = (d = Present_Deed)"

definition dedicated_under_vow :: "dedicated_item \<Rightarrow> bool" where
  "dedicated_under_vow d = True"

lemma a_performed_vow_dedicates_a_choice_as_well_as_an_act:
  "(\<forall>d. dedicated_by_performance d \<longrightarrow> dedicated_under_vow d) \<and>
    (\<exists>d. dedicated_under_vow d \<and> \<not> dedicated_by_performance d)"
  by (auto simp: dedicated_by_performance_def dedicated_under_vow_def intro: exI[where x=Future_Choice])

lemma ordination_and_profession_both_admit_spiritual_solemnization:
  fixes fullyDedicated consecrated solemn :: "'a \<Rightarrow> bool"
    and orders profession :: "'a"
  assumes "fullyDedicated orders \<and> consecrated orders"
    "fullyDedicated profession \<and> consecrated profession"
    "\<forall> a. fullyDedicated a \<longrightarrow> consecrated a \<longrightarrow> solemn a"
  shows "solemn orders \<and> solemn profession"
  using assms by blast

lemma a_vow_requires_control_over_what_it_binds:
  fixes underAnother hasConsent inOwnPower firmlyBound :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "underAnother act"
    "\<not> hasConsent act"
    "\<forall> a. underAnother a \<longrightarrow> inOwnPower a \<longrightarrow> hasConsent a"
    "\<forall> a. firmlyBound a \<longrightarrow> inOwnPower a"
  shows "\<not> firmlyBound act"
  using assms by blast

lemma deliberative_capacity_and_freedom_from_guardianship_are_separate:
  fixes deliberates underGuardianship irrevocablyBinds :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "deliberates child"
    "underGuardianship child"
    "\<forall> p. underGuardianship p \<longrightarrow> \<not> irrevocablyBinds p"
  shows "\<not> (\<forall> p. deliberates p \<longrightarrow> irrevocablyBinds p)"
  using assms by blast

lemma commutation_of_a_vow_involves_a_substitute_work:
  fixes requiresInstead :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and releasedOriginal :: "'v \<Rightarrow> bool"
    and commutation dispensation :: "'v"
    and substitute :: "'a"
  assumes "requiresInstead commutation substitute"
    "releasedOriginal dispensation"
    "\<forall> a. \<not> requiresInstead dispensation a"
  shows "releasedOriginal dispensation \<and> commutation \<noteq> dispensation"
  using assms by metis

lemma a_dispensation_cannot_remove_an_essential_condition_while_preserving_the_state:
  fixes retainsReligiousState retainsContinenceDuty :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. retainsReligiousState p \<longrightarrow> retainsContinenceDuty p"
  shows "\<not> (\<exists> p. retainsReligiousState p \<and> \<not> retainsContinenceDuty p)"
  using assms by blast

lemma dispensation_requires_authority_to_decide_for_the_recipient:
  fixes grantsDispensation authorizedToDetermine representsRecipient :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. grantsDispensation p \<longrightarrow> authorizedToDetermine p"
    "\<forall> p. authorizedToDetermine p \<longrightarrow> representsRecipient p"
  shows "\<forall> p. grantsDispensation p \<longrightarrow> representsRecipient p"
  using assms by blast

end
