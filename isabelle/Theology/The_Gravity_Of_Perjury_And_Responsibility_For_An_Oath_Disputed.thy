theory The_Gravity_Of_Perjury_And_Responsibility_For_An_Oath_Disputed
  imports What_Is_Sworn_And_What_The_Speaker_Believes_Disputed
begin

lemma leniency_for_an_oath_obtained_under_duress_only_settles_its_gravity_if_penalty_measures_guilt:
  fixes deservesFullPenalty grave :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "\<not> deservesFullPenalty omission"
    "\<forall> a. grave a \<longrightarrow> deservesFullPenalty a"
  shows "\<not> grave omission"
  using assms by blast

lemma a_comparison_of_witnesses_does_not_remove_the_question_of_awareness_when_someone_misspeaks:
  fixes deliberate :: "'a \<Rightarrow> bool"
    and solemnOath unwittingSlip :: "'a"
  assumes "deliberate solemnOath"
    "\<not> deliberate unwittingSlip"
  shows "\<not> (deliberate solemnOath \<longleftrightarrow> deliberate unwittingSlip)"
  using assms by blast

lemma lack_of_automatic_infamy_excludes_a_grave_fault_only_if_all_grave_faults_incur_it:
  fixes automaticInfamy grave :: "'a \<Rightarrow> bool"
    and falseAssertion :: "'a"
  assumes "\<not> automaticInfamy falseAssertion"
    "\<forall> a. grave a \<longrightarrow> automaticInfamy a"
  shows "\<not> grave falseAssertion"
  using assms by blast

lemma the_levitical_prohibition_and_the_gravity_premise_jointly_yield_the_contrary_on_perjury:
  fixes opposesDivinePrecept grave :: "'a \<Rightarrow> bool"
    and perjury :: "'a"
  assumes "opposesDivinePrecept perjury"
    "\<forall> a. opposesDivinePrecept a \<longrightarrow> grave a"
  shows "grave perjury"
  using assms by blast

lemma leniency_in_a_case_of_duress_is_compatible_with_a_distinct_obligation_of_conscience:
  fixes owesUnderOath :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and lesserPenalty :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
    and coercer god :: "'p"
  assumes "\<not> owesUnderOath undertaking coercer"
    "owesUnderOath undertaking god"
    "lesserPenalty undertaking"
  shows "(coercer \<noteq> god \<and> \<not> (\<forall> p. owesUnderOath undertaking p)) \<and> lesserPenalty undertaking"

proof -
  have distinction: "coercer \<noteq> god \<and> \<not> (\<forall> p. owesUnderOath undertaking p)"
    by (rule removal_of_the_extorters_claim_and_a_duty_of_conscience_are_distinguished_by_their_recipients[where owesUnderOath=owesUnderOath and undertaking=undertaking]) (use assms in auto)+
  from distinction assms(3) show ?thesis by (rule conjI)
qed

lemma an_unnoticed_slip_lacks_the_intention_to_swear_that_a_deliberate_joke_can_retain:
  fixes intendsOath formalPerjury :: "'a \<Rightarrow> bool"
    and slip joke :: "'a"
  assumes "\<not> intendsOath slip"
    "intendsOath joke"
    "\<forall> a. formalPerjury a \<longrightarrow> intendsOath a"
  shows "(\<not> formalPerjury slip) \<and> \<not> (\<forall> a. a = joke \<longrightarrow> \<not> intendsOath a)"
  using assms by blast

lemma a_judgment_of_grave_fault_and_a_declaration_of_infamy_can_have_distinct_conditions:
  fixes grave automaticInfamy :: "'a \<Rightarrow> bool"
    and falseAssertion :: "'a"
  assumes "grave falseAssertion"
    "\<not> automaticInfamy falseAssertion"
  shows "\<not> (\<forall> a. grave a \<longrightarrow> automaticInfamy a)"
  using assms by blast

lemma the_objections_dilemma_about_requesting_an_oath_needs_its_two_knowledge_cases_to_be_exhaustive:
  fixes alreadyCertain expectsFalse objectionApplies :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. alreadyCertain a \<or> expectsFalse a"
    "\<forall> a. alreadyCertain a \<longrightarrow> objectionApplies a"
    "\<forall> a. expectsFalse a \<longrightarrow> objectionApplies a"
  shows "\<forall> a. objectionApplies a"
  using assms by blast

lemma the_objection_from_receiving_to_requiring_an_oath_depends_on_attributing_consent_to_the_recipient:
  fixes receives consents culpable :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. receives a \<longrightarrow> consents a"
    "\<forall> a. consents a \<longrightarrow> culpable a"
  shows "\<forall> a. receives a \<longrightarrow> culpable a"
  using assms by blast

lemma the_witness_in_leviticus_is_taken_to_owe_disclosure_on_the_objections_reading:
  fixes knowsFalse witness dutyToDeclare :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "knowsFalse person"
    "witness person"
    "\<forall> p. knowsFalse p \<longrightarrow> witness p \<longrightarrow> dutyToDeclare p"
  shows "dutyToDeclare person"
  using assms by blast

lemma the_contrarys_analogy_needs_a_bridge_from_receiving_a_pledge_to_requesting_false_testimony:
  fixes permitted :: "'a \<Rightarrow> bool"
    and receivingPledge requiringOath :: "'a"
  assumes "permitted receivingPledge"
    "permitted receivingPledge \<longrightarrow> permitted requiringOath"
  shows "permitted requiringOath"
  using assms by blast

lemma someone_can_expect_truthful_testimony_while_still_lacking_knowledge_of_the_fact:
  fixes expectsTruth knowsTruth knowsFalse :: "'p \<Rightarrow> bool"
    and petitioner :: "'p"
  assumes "expectsTruth petitioner"
    "\<not> knowsTruth petitioner"
    "\<not> knowsFalse petitioner"
  shows "expectsTruth petitioner \<and> \<not> (\<forall> p. knowsTruth p \<or> knowsFalse p)"
  using assms by blast

lemma augustines_distinction_turns_on_the_receivers_own_initiative_in_exacting_a_known_false_oath:
  fixes receives activelyCompels knownFalse exceptionApplies :: "'a \<Rightarrow> bool"
    and receipt :: "'a"
  assumes "receives receipt"
    "\<not> activelyCompels receipt"
    "\<forall> a. exceptionApplies a \<longrightarrow> activelyCompels a \<and> knownFalse a"
  shows "receives receipt \<and> \<not> exceptionApplies receipt"
  using assms by blast

lemma the_earlier_argument_on_fraternal_correction_applies_to_private_perjury_without_injury_to_another:
  fixes restores protectsReputation :: "'a \<Rightarrow> bool"
    and correction :: "'a"
    and withinPrivateCase :: "bool"
  assumes "restores correction"
    "protectsReputation correction"
    "withinPrivateCase"
  shows "withinPrivateCase \<and> \<not> (\<forall> a. restores a \<longrightarrow> \<not> protectsReputation a)"
  by (rule conjI[OF assms(3)]; rule private_amendment_can_preserve_both_conscience_and_reputation[where restores=restores and protectsReputation=protectsReputation and privateApproach=correction, OF assms(1,2)])

lemma the_truthful_pledge_has_a_good_of_fidelity_that_a_false_attestation_cannot_supply:
  fixes providesFidelity usefulUnderThisTitle :: "'a \<Rightarrow> bool"
    and truePledge falsePledge :: "'a"
  assumes "providesFidelity truePledge"
    "\<not> providesFidelity falsePledge"
    "\<forall> a. usefulUnderThisTitle a \<longleftrightarrow> providesFidelity a"
  shows "usefulUnderThisTitle truePledge \<and> \<not> usefulUnderThisTitle falsePledge"
  using assms by blast

end
