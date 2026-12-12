theory False_Accusations_Fault_And_Reciprocal_Justice_Disputed
  imports Public_Duties_And_The_Record_Of_An_Accusation_Disputed
begin

lemma a_reasonable_error_defeats_the_identification_of_every_false_charge_with_malicious_calumny:
  fixes falseCharge malicious :: "'c \<Rightarrow> bool"
    and mistakenCharge :: "'c"
  assumes "falseCharge mistakenCharge"
    "\<not> malicious mistakenCharge"
  shows "\<not> (\<forall> c. falseCharge c \<longrightarrow> malicious c)"
  using assms by blast

lemma the_absence_of_a_general_duty_to_accuse_does_not_settle_the_duties_of_an_accuser_who_has_undertaken_a_case:
  fixes publicMatter provable obligatoryAccusation :: "'c \<Rightarrow> bool"
    and claim :: "'c"
  assumes "publicMatter claim"
    "\<not> provable claim"
    "\<forall> c. obligatoryAccusation c \<longrightarrow> provable c"
  shows "publicMatter claim \<and> \<not> obligatoryAccusation claim"
  using assms by (rule the_obligation_to_accuse_depends_on_the_common_good_and_the_ability_to_prove)

lemma a_permitted_withdrawal_in_the_cited_canon_refutes_a_ban_on_every_withdrawal:
  fixes withdrawn byAgreement wrongful :: "'c \<Rightarrow> bool"
    and proceeding :: "'c"
  assumes "withdrawn proceeding"
    "byAgreement proceeding"
    "\<forall> c. byAgreement c \<longrightarrow> \<not> wrongful c"
  shows "\<not> (\<forall> c. withdrawn c \<longrightarrow> wrongful c)"
  using assms by blast

lemma the_canonical_threefold_division_distinguishes_injury_to_the_accused_from_corrupting_the_proceeding:
  fixes calumny betraysCharge wrongfulWithdrawal injuresAccused injuresProceeding :: "'c \<Rightarrow> bool"
    and matter :: "'c"
  assumes "calumny matter \<or> betraysCharge matter \<or> wrongfulWithdrawal matter"
    "\<forall> c. calumny c \<longrightarrow> injuresAccused c"
    "\<forall> c. betraysCharge c \<longrightarrow> injuresProceeding c"
    "\<forall> c. wrongfulWithdrawal c \<longrightarrow> injuresProceeding c"
  shows "injuresAccused matter \<or> injuresProceeding matter"
  using assms by blast

datatype ground_of_false_charge = Charge_Malice | Rash_Belief | Reasonable_Error
lemma a_false_accusation_can_be_rash_without_satisfying_either_malice_or_reasonable_error:
  "\<exists>g :: ground_of_false_charge. g \<noteq> Charge_Malice \<and> g \<noteq> Reasonable_Error"
  by (rule exI[of _ Rash_Belief], simp)

lemma betrayal_of_an_undertaken_charge_requires_a_duty_specific_to_the_proceeding:
  fixes undertook criminalPrevarication :: "'c \<Rightarrow> bool"
    and unfiled :: "'c"
  assumes "\<not> undertook unfiled"
    "\<forall> c. criminalPrevarication c \<longrightarrow> undertook c"
  shows "\<not> criminalPrevarication unfiled"
  using assms by blast

lemma correcting_a_discovered_false_charge_and_an_authorized_public_termination_supply_two_orderly_grounds_of_withdrawal:
  fixes correctedWithConsent terminatedByAuthority orderly :: "'c \<Rightarrow> bool"
    and matter :: "'c"
  assumes "correctedWithConsent matter \<or> terminatedByAuthority matter"
    "\<forall> c. correctedWithConsent c \<longrightarrow> orderly c"
    "\<forall> c. terminatedByAuthority c \<longrightarrow> orderly c"
  shows "orderly matter"
  using assms by blast

lemma the_canonical_acquittal_for_a_reasonable_error_defeats_automatic_reciprocal_penalty_after_failed_proof:
  fixes failedProof reciprocalPenalty :: "'c \<Rightarrow> bool"
    and reasonableError :: "'c"
  assumes "failedProof reasonableError"
    "\<not> reciprocalPenalty reasonableError"
  shows "\<not> (\<forall> c. failedProof c \<longrightarrow> reciprocalPenalty c)"
  using assms by blast

lemma the_objection_about_remission_assumes_that_the_wrong_has_exactly_one_right_holder:
  fixes privateInjury publicInjury :: "'c \<Rightarrow> bool"
    and falseCharge :: "'c"
  assumes "privateInjury falseCharge"
    "publicInjury falseCharge"
  shows "\<not> (\<forall> c. privateInjury c \<longrightarrow> \<not> publicInjury c)"
  using assms by blast

lemma the_second_penalty_objection_depends_on_counting_both_effects_under_the_same_ground:
  fixes ground :: "'s \<Rightarrow> 'g"
    and mayBeJoined :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and one other :: "'s"
  assumes "ground one = ground other"
    "\<forall> x y. ground x = ground y \<longrightarrow> \<not> mayBeJoined x y"
  shows "\<not> mayBeJoined one other"
  using assms by blast

lemma the_quotation_attributed_to_hadrian_specifies_a_reciprocity_premise_beyond_equal_standing:
  "\<exists>(standing :: bool \<Rightarrow> nat) (exposure :: bool \<Rightarrow> nat). standing True = standing False \<and> exposure True \<noteq> exposure False"
  by (rule equal_standing_alone_does_not_fix_a_rule_of_reciprocity)

lemma a_reasonable_involuntary_error_lacks_the_voluntary_injury_presupposed_by_the_historical_reciprocal_sanction:
  fixes justifiedMistake intendedHarm liable :: "'c \<Rightarrow> bool"
    and accusation :: "'c"
  assumes "justifiedMistake accusation"
    "\<forall> c. justifiedMistake c \<longrightarrow> \<not> intendedHarm c"
    "\<forall> c. liable c \<longrightarrow> intendedHarm c"
  shows "\<not> liable accusation"
  using assms by blast

lemma forgiveness_of_the_injured_persons_claim_and_remission_of_the_public_claim_require_different_authority:
  fixes privateClaimReleased competentToRelease lawfulRelease :: "'c \<Rightarrow> bool"
    and matter :: "'c"
  assumes "privateClaimReleased matter"
    "\<not> competentToRelease matter"
    "\<forall> c. lawfulRelease c \<longrightarrow> competentToRelease c"
  shows "privateClaimReleased matter \<and> \<not> lawfulRelease matter"
  using assms by (rule forgiving_a_private_injury_does_not_alone_settle_the_public_office)

lemma repair_for_an_intended_injury_and_a_loss_of_reputation_can_have_distinct_explanatory_grounds:
  fixes ground :: "'s \<Rightarrow> 'g"
    and reparation infamy :: "'s"
    and intendedInjury malice :: "'g"
  assumes "ground reparation = intendedInjury"
    "ground infamy = malice"
    "intendedInjury \<noteq> malice"
  shows "reparation \<noteq> infamy"
  using assms by metis

end
