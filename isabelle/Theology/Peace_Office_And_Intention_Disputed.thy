theory Peace_Office_And_Intention_Disputed
  imports Consecration_Jurisdiction_And_Communion_Disputed Charity_And_Public_Peace
begin

lemma the_objection_from_matthew_twenty_six_reads_the_warned_of_consequence_as_applying_to_every_instance:
  fixes inQuestion penalized wrongful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. inQuestion a \<longrightarrow> penalized a"
    "\<forall> a. penalized a \<longrightarrow> wrongful a"
  shows "\<forall> a. inQuestion a \<longrightarrow> wrongful a"
  using assms by blast

lemma the_objection_joins_the_sermon_on_the_mount_and_romans_under_a_universal_reading_of_nonresistance:
  fixes outwardResistance contradictsPrecept wrongful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. outwardResistance a \<longrightarrow> contradictsPrecept a"
    "\<forall> a. contradictsPrecept a \<longrightarrow> wrongful a"
  shows "\<forall> a. outwardResistance a \<longrightarrow> wrongful a"
  using assms by blast

lemma the_objection_from_peace_treats_every_public_conflict_as_contrary_to_the_act_of_a_virtue:
  fixes publicConflict opposesVirtuousPeace wrongful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. publicConflict a \<longrightarrow> opposesVirtuousPeace a"
    "\<forall> a. opposesVirtuousPeace a \<longrightarrow> wrongful a"
  shows "\<forall> a. publicConflict a \<longrightarrow> wrongful a"
  using assms by blast

lemma the_objection_about_tournaments_infers_the_status_of_an_end_from_the_prohibition_of_one_associated_practice:
  fixes permissibleEnd :: "'e \<Rightarrow> bool"
    and associated :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and permissiblePractice :: "'a \<Rightarrow> bool"
    and endAtIssue :: "'e"
    and tournament :: "'a"
  assumes "associated tournament endAtIssue"
    "\<not> permissiblePractice tournament"
    "\<forall> e a. permissibleEnd e \<longrightarrow> associated a e \<longrightarrow> permissiblePractice a"
  shows "\<not> permissibleEnd endAtIssue"
  using assms by blast

lemma augustines_reading_of_luke_distinguishes_the_admonition_against_extortion_from_a_requirement_to_abandon_ones_office:
  fixes mustLeave toldToLeave warnedAgainstExtortion :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "warnedAgainstExtortion hearer"
    "\<not> toldToLeave hearer"
    "\<forall> p. mustLeave p \<longrightarrow> toldToLeave p"
  shows "warnedAgainstExtortion hearer \<and> \<not> mustLeave hearer"
  using assms by blast

lemma the_spiritual_reading_of_the_warning_in_matthew_need_not_predict_the_manner_of_a_persons_death:
  fixes withinWarning diesAsDescribed unrepentant incursSpiritualLoss :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "withinWarning person"
    "\<not> diesAsDescribed person"
    "unrepentant person"
    "\<forall> p. withinWarning p \<longrightarrow> unrepentant p \<longrightarrow> incursSpiritualLoss p"
  shows "\<exists> p. incursSpiritualLoss p \<and> \<not> diesAsDescribed p"
  using assms by blast

lemma a_standing_disposition_of_nonretaliation_and_an_outward_case_are_distinct_objects_of_a_precept:
  fixes preparedToForgo :: "'p \<Rightarrow> bool"
    and forgoesIn :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person :: "'p"
    and occasion :: "'a"
  assumes "preparedToForgo person"
    "\<not> forgoesIn person occasion"
  shows "\<not> (\<forall> p. preparedToForgo p \<longrightarrow> (\<forall> a. forgoesIn p a))"
  using assms by blast

lemma the_priority_of_peace_as_an_end_excludes_making_conflict_its_own_final_end:
  fixes orderedTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and conflict peace :: "'g"
  assumes "orderedTo conflict peace"
    "\<forall> g. \<not> orderedTo g g"
  shows "conflict \<noteq> peace"
  using assms by metis

lemma one_prohibited_practice_can_be_classified_by_its_harm_without_a_universal_judgment_about_every_practice:
  fixes belongsToClass harmful fallsUnderProhibition :: "'a \<Rightarrow> bool"
    and comparison :: "'a"
  assumes "belongsToClass comparison"
    "\<not> harmful comparison"
    "\<forall> a. fallsUnderProhibition a \<longrightarrow> harmful a"
  shows "\<not> (\<forall> a. belongsToClass a \<longrightarrow> fallsUnderProhibition a)"
  using assms by blast

lemma the_objection_from_gregorys_shepherd_requires_identifying_an_office_of_care_with_one_specific_means:
  fixes shepherd owesCare chargedWithSpecificAct :: "'p \<Rightarrow> bool"
    and prelate :: "'p"
  assumes "shepherd prelate"
    "\<forall> p. shepherd p \<longrightarrow> owesCare p"
    "\<forall> p. owesCare p \<longrightarrow> chargedWithSpecificAct p"
  shows "chargedWithSpecificAct prelate"
  using assms by blast

lemma leos_account_of_a_bishops_presence_does_not_alone_identify_the_function_performed_there:
  fixes attended performedRole :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "attended bishop"
    "\<forall> p. attended p \<longrightarrow> performedRole p"
  shows "performedRole bishop"
  using assms by blast

lemma the_objection_from_romans_treats_counsel_and_personal_execution_as_equivalent_under_the_same_office:
  fixes mayCounsel mayPerform :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and cleric :: "'p"
    and matter :: "'a"
  assumes "mayCounsel cleric matter"
    "\<forall> p a. mayCounsel p a \<longrightarrow> mayPerform p a"
  shows "mayPerform cleric matter"
  using assms by blast

lemma the_objection_from_merit_requires_a_meritorious_act_for_one_person_to_be_fitting_for_every_office:
  fixes meritorious fitting :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and layperson cleric :: "'p"
    and act :: "'a"
  assumes "meritorious layperson act"
    "\<forall> p q a. meritorious p a \<longrightarrow> fitting q a"
  shows "fitting cleric act"
  using assms by blast

lemma the_command_to_peter_is_applied_to_the_ministry_he_represents_in_the_opposing_reading:
  fixes inRepresentedOffice boundByRestraint :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "inRepresentedOffice bishop"
    "\<forall> p. inRepresentedOffice p \<longrightarrow> boundByRestraint p"
  shows "boundByRestraint bishop"
  using assms by blast

lemma a_shepherd_can_discharge_a_duty_of_care_by_spiritual_ministry:
  fixes prayerOrCounsel servesFlock consonantWithOffice :: "'a \<Rightarrow> bool"
    and ministry :: "'a"
  assumes "prayerOrCounsel ministry"
    "\<forall> a. prayerOrCounsel a \<longrightarrow> servesFlock a"
    "\<forall> a. prayerOrCounsel a \<longrightarrow> consonantWithOffice a"
  shows "\<exists> a. servesFlock a \<and> consonantWithOffice a"
  using assms by blast

lemma spiritual_attendance_gives_a_counterexample_to_identifying_every_bystanders_office_with_the_same_activity:
  fixes present suppliesPastoralCare performsExcludedAct :: "'p \<Rightarrow> bool"
    and cleric :: "'p"
  assumes "present cleric"
    "suppliesPastoralCare cleric"
    "\<not> performsExcludedAct cleric"
  shows "suppliesPastoralCare cleric \<and> \<not> (\<forall> p. present p \<longrightarrow> performsExcludedAct p)"
  using assms by blast

lemma responsibility_for_an_end_does_not_require_personal_execution_of_each_related_act:
  fixes holdsOffice :: "'p \<Rightarrow> bool"
    and incompatible :: "'a \<Rightarrow> bool"
    and permitted oversees :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and minister :: "'p"
    and task :: "'a"
  assumes "holdsOffice minister"
    "incompatible task"
    "\<forall> p a. holdsOffice p \<longrightarrow> permitted p a \<longrightarrow> \<not> incompatible a"
    "oversees minister task"
  shows "oversees minister task \<and> \<not> permitted minister task"
proof (rule conjI)
  show "oversees minister task" using assms(4) .
  from assms(1-3) show "\<not> permitted minister task" by (rule a_role_can_exclude_an_act_on_account_of_its_own_office)
qed

lemma a_vow_can_change_what_is_permitted_for_its_bearer_even_when_an_act_is_honorable_in_another_state:
  fixes permitted :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and boundByVow :: "'p \<Rightarrow> bool"
    and conflictsWithVow :: "'a \<Rightarrow> bool"
    and married vowed :: "'p"
    and act :: "'a"
  assumes "permitted married act"
    "boundByVow vowed"
    "conflictsWithVow act"
    "\<forall> p a. boundByVow p \<longrightarrow> conflictsWithVow a \<longrightarrow> \<not> permitted p a"
  shows "permitted married act \<and> \<not> permitted vowed act"
  using assms by blast

end
