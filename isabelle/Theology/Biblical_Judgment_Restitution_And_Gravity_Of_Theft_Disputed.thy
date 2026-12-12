theory Biblical_Judgment_Restitution_And_Gravity_Of_Theft_Disputed
  imports Custody_Injustice_And_The_Kinds_Of_Involuntariness_Disputed
begin

lemma sirachs_maxim_and_the_reading_of_exodus_require_a_question_about_the_description_of_the_act:
  fixes commanded theft unlawful :: "'a \<Rightarrow> bool"
    and exodusEvent :: "'a"
  assumes "\<forall> a. commanded a \<longrightarrow> \<not> unlawful a"
    "commanded exodusEvent"
    "theft exodusEvent"
  shows "\<not> (\<forall> a. theft a \<longrightarrow> unlawful a)"
  using assms by blast

lemma the_finder_objection_turns_on_describing_every_finding_as_an_unjust_appropriation:
  fixes finding legitimate theft :: "'a \<Rightarrow> bool"
    and caseInPoint :: "'a"
  assumes "finding caseInPoint"
    "legitimate caseInPoint"
    "\<forall> a. finding a \<longrightarrow> theft a"
  shows "\<exists> a. theft a \<and> legitimate a"
  using assms by blast

lemma the_depositor_objection_assumes_that_ownership_suffices_for_preserving_justice_in_recovery:
  fixes ownThing preservesEquality allegedTheft :: "'a \<Rightarrow> bool"
    and recovery :: "'a"
  assumes "ownThing recovery"
    "allegedTheft recovery"
    "\<forall> a. ownThing a \<longrightarrow> preservesEquality a"
  shows "\<exists> a. allegedTheft a \<and> preservesEquality a"
  using assms by blast

lemma the_exodus_prohibition_applies_once_the_act_has_been_classified_as_theft:
  fixes theft forbidden :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "\<forall> a. theft a \<longrightarrow> forbidden a"
    "theft deed"
  shows "forbidden deed"
  using assms by blast

lemma a_compensatory_award_changes_what_is_due_on_aquinass_reading_of_exodus:
  fixes awardedAsCompensation dueToRecipient violatesTitle :: "'a \<Rightarrow> bool"
    and exodusEvent :: "'a"
  assumes "awardedAsCompensation exodusEvent"
    "\<forall> a. awardedAsCompensation a \<longrightarrow> dueToRecipient a"
    "\<forall> a. violatesTitle a \<longrightarrow> \<not> dueToRecipient a"
  shows "\<not> violatesTitle exodusEvent"
  using assms by blast

lemma receiving_a_found_possession_to_restore_it_to_its_owner_can_be_authorized_custody:
  fixes holdsAnothers authorized unjustAppropriation theft :: "'a \<Rightarrow> bool"
    and temporaryCustody :: "'a"
  assumes "holdsAnothers temporaryCustody"
    "authorized temporaryCustody"
    "\<forall> a. authorized a \<longrightarrow> \<not> unjustAppropriation a"
    "\<forall> a. theft a \<longrightarrow> unjustAppropriation a"
  shows "holdsAnothers temporaryCustody \<and> \<not> theft temporaryCustody"
  using assms by (rule receiving_anothers_good_with_authorization_excludes_unjust_appropriation)

lemma a_private_title_does_not_settle_which_obligation_is_left_after_an_irregular_recovery:
  fixes debtToHolder dutyOfPublicRepair :: "'a \<Rightarrow> bool"
    and depositCase disputedTitle :: "'a"
  assumes "debtToHolder depositCase"
    "\<not> debtToHolder disputedTitle"
    "dutyOfPublicRepair disputedTitle"
  shows "debtToHolder depositCase \<and> dutyOfPublicRepair disputedTitle \<and> \<not> (\<forall> a. dutyOfPublicRepair a \<longrightarrow> debtToHolder a)"
  using assms by blast

lemma the_proverbs_objection_requires_an_unqualified_reading_of_the_description_as_a_small_fault:
  fixes grave mortal :: "'a \<Rightarrow> bool"
    and theftUnderDiscussion :: "'a"
  assumes "\<not> grave theftUnderDiscussion"
    "\<forall> a. mortal a \<longrightarrow> grave a"
  shows "\<not> mortal theftUnderDiscussion"
  using assms by blast

lemma the_exodus_compensation_schedule_distinguishes_oxen_and_sheep_within_financial_reparation:
  fixes count :: nat assumes "0 < count"
  shows "4 * count < 5 * count \<and> 5 * count - 4 * count = count"
  using assms by arith

lemma a_small_object_gives_the_proportionality_objection_an_instance_without_yet_assessing_intention:
  fixes smallLoss deservesEternalPenalty classedAsTheft :: "'a \<Rightarrow> bool"
    and pen :: "'a"
  assumes "classedAsTheft pen"
    "smallLoss pen"
    "\<forall> a. smallLoss a \<longrightarrow> \<not> deservesEternalPenalty a"
  shows "\<not> (\<forall> a. classedAsTheft a \<longrightarrow> deservesEternalPenalty a)"
  using assms by blast

lemma the_zechariah_argument_adds_a_theological_premise_about_the_basis_of_divine_condemnation:
  fixes condemned mortal :: "'a \<Rightarrow> bool"
    and wrongdoing :: "'a"
  assumes "condemned wrongdoing"
    "\<forall> a. condemned a \<longrightarrow> mortal a"
  shows "mortal wrongdoing"
  using assms by blast

lemma relative_gravity_in_proverbs_is_compatible_with_the_presence_of_a_fault:
  fixes gravity :: "'a \<Rightarrow> nat"
    and one graver :: "'a"
  assumes "0 < gravity one"
    "gravity one < gravity graver"
  shows "0 < gravity graver \<and> gravity one \<noteq> 0"
  using assms by arith

lemma a_repairable_injury_explains_why_a_civil_remedy_does_not_settle_spiritual_gravity:
  fixes grave repairable financialRemedy capitalPenalty :: "'a \<Rightarrow> bool"
    and loss :: "'a"
  assumes "grave loss"
    "repairable loss"
    "\<forall> a. repairable a \<longrightarrow> financialRemedy a"
    "\<forall> a. financialRemedy a \<longrightarrow> \<not> capitalPenalty a"
  shows "grave loss \<and> \<not> capitalPenalty loss"
  using assms by blast

lemma equal_small_losses_can_receive_different_moral_judgments_when_the_intentions_differ:
  fixes amount :: "'a \<Rightarrow> nat"
    and malicious :: "'a \<Rightarrow> bool"
    and presumedConsent intendedInjury :: "'a"
  assumes "amount presumedConsent = amount intendedInjury"
    "\<not> malicious presumedConsent"
    "malicious intendedInjury"
  shows "\<not> (\<forall> a b. amount a = amount b \<longrightarrow> (malicious a \<longleftrightarrow> malicious b))"
  using assms by blast

end
