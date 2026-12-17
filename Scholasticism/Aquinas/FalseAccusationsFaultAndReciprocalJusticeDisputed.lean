import Scholasticism.Aquinas.PublicDutiesAndTheRecordOfAnAccusationDisputed

namespace Aquinas.FalseAccusationsFaultAndReciprocalJusticeDisputed

/-- II-II.68.3, arg. 1. The objection considers a false allegation made under a mistake of fact. It challenges the equation between falsity of the allegation and malice of its author. -/
theorem a_reasonable_error_defeats_the_identification_of_every_false_charge_with_malicious_calumny
    {C : Type}
    (falseCharge malicious : C → Prop)
    (mistakenCharge : C)
    (fact : falseCharge mistakenCharge)
    (excusingMistake : ¬ malicious mistakenCharge) :
    ¬ (∀ c, falseCharge c → malicious c) := fun h => excusingMistake (h mistakenCharge fact)

/-- II-II.68.3, arg. 2. The objection appeals to the earlier limits on accusation. A matter of common concern may impose no duty to undertake a charge where adequate proof is lacking. -/
theorem the_absence_of_a_general_duty_to_accuse_does_not_settle_the_duties_of_an_accuser_who_has_undertaken_a_case
    {C : Type}
    (publicMatter provable obligatoryAccusation : C → Prop)
    (claim : C)
    (commonConcern : publicMatter claim)
    (unsupported : ¬ provable claim)
    (evidence : ∀ c, obligatoryAccusation c → provable c) :
    publicMatter claim ∧ ¬ obligatoryAccusation claim := Aquinas.JusticeAndAccusation.the_obligation_to_accuse_depends_on_the_common_good_and_the_ability_to_prove publicMatter provable obligatoryAccusation claim commonConcern unsupported evidence

/-- II-II.68.3, arg. 3. The objection cites a historical case of withdrawal by agreement when a charge could not be proved and the accused is innocent. It challenges the unqualified classification of withdrawal as unjust. -/
theorem a_permitted_withdrawal_in_the_cited_canon_refutes_a_ban_on_every_withdrawal
    {C : Type}
    (withdrawn byAgreement wrongful : C → Prop)
    (proceeding : C)
    (cessation : withdrawn proceeding)
    (accord : byAgreement proceeding)
    (canon : ∀ c, byAgreement c → ¬ wrongful c) :
    ¬ (∀ c, withdrawn c → wrongful c) := fun h => canon proceeding accord (h proceeding cessation)

/-- II-II.68.3, s. c.. The contrary names calumny, misperformance of an undertaken prosecution and wrongful withdrawal. The first targets the accused and the latter two can injure the public proceeding. -/
theorem the_canonical_threefold_division_distinguishes_injury_to_the_accused_from_corrupting_the_proceeding
    {C : Type}
    (calumny betraysCharge wrongfulWithdrawal injuresAccused injuresProceeding : C → Prop)
    (matter : C)
    (classification : calumny matter ∨ betraysCharge matter ∨ wrongfulWithdrawal matter)
    (individual : ∀ c, calumny c → injuresAccused c)
    (publicOne : ∀ c, betraysCharge c → injuresProceeding c)
    (publicTwo : ∀ c, wrongfulWithdrawal c → injuresProceeding c) :
    injuresAccused matter ∨ injuresProceeding matter := classification.elim (fun h => Or.inl (individual matter h)) (fun h => Or.inr (h.elim (publicOne matter) (publicTwo matter)))

inductive GroundOfFalseCharge where
  | malice | rashBelief | reasonableError
  deriving DecidableEq

/-- II-II.68.3, ad 1. Credulous rashness is a third possibility. -/
theorem a_false_accusation_can_be_rash_without_satisfying_either_malice_or_reasonable_error :
    ∃ g : GroundOfFalseCharge, g ≠ .malice ∧ g ≠ .reasonableError :=
  ⟨.rashBelief, by decide, by decide⟩

/-- II-II.68.3, ad 2. The reply limits the wrongful procedural act to dishonest breach of an undertaking. Mere failure to initiate a charge does not meet that condition. -/
theorem betrayal_of_an_undertaken_charge_requires_a_duty_specific_to_the_proceeding
    {C : Type}
    (undertook criminalPrevarication : C → Prop)
    (unfiled : C)
    (noUndertaking : ¬ undertook unfiled)
    (definitionOfBreach : ∀ c, criminalPrevarication c → undertook c) :
    ¬ criminalPrevarication unfiled := fun h => noUndertaking (definitionOfBreach unfiled h)

/-- II-II.68.3, ad 3. The reply names discovery of falsity with mutual consent and a termination by the public authority responsible for the common good. These are alternatives to disorderly abandonment. -/
theorem correcting_a_discovered_false_charge_and_an_authorized_public_termination_supply_two_orderly_grounds_of_withdrawal
    {C : Type}
    (correctedWithConsent terminatedByAuthority orderly : C → Prop)
    (matter : C)
    (grounds : correctedWithConsent matter ∨ terminatedByAuthority matter)
    (consent : ∀ c, correctedWithConsent c → orderly c)
    (office : ∀ c, terminatedByAuthority c → orderly c) :
    orderly matter := grounds.elim (consent matter) (office matter)

/-- II-II.68.4, arg. 1. The objector cites a judge’s acquittal of someone who made a reasonable mistake, establishing an exception to an automatic inference from failure to prove. -/
theorem the_canonical_acquittal_for_a_reasonable_error_defeats_automatic_reciprocal_penalty_after_failed_proof
    {C : Type}
    (failedProof reciprocalPenalty : C → Prop)
    (reasonableError : C)
    (failed : failedProof reasonableError)
    (acquittal : ¬ reciprocalPenalty reasonableError) :
    ¬ (∀ c, failedProof c → reciprocalPenalty c) := fun h => acquittal (h reasonableError failed)

/-- II-II.68.4, arg. 2. The objector treats a private injury and an injury to public justice as exhaustive alternatives. A single wrong affecting both rights supplies the omitted possibility. -/
theorem the_objection_about_remission_assumes_that_the_wrong_has_exactly_one_right_holder
    {C : Type}
    (privateInjury publicInjury : C → Prop)
    (falseCharge : C)
    (individual : privateInjury falseCharge)
    (common : publicInjury falseCharge) :
    ¬ (∀ c, privateInjury c → ¬ publicInjury c) := fun h => h falseCharge individual common

/-- II-II.68.4, arg. 3. The objection joins Nahum 1 with Gelasius on infamy. Its prohibition of duplication requires first identifying the grounds of the two effects as the same. -/
theorem the_second_penalty_objection_depends_on_counting_both_effects_under_the_same_ground
    {S G : Type}
    (ground : S → G)
    (mayBeJoined : S → S → Prop)
    (one other : S)
    (identityOfGround : ground one = ground other)
    (nonDuplication : ∀ x y, ground x = ground y → ¬ mayBeJoined x y) :
    ¬ mayBeJoined one other := nonDuplication one other identityOfGround

/-- II-II.68.4, s. c.. The contrary cites Hadrian for a historical rule of reciprocity. The earlier countermodel shows why that principle adds content to a premise of equal standing. -/
theorem the_quotation_attributed_to_hadrian_specifies_a_reciprocity_premise_beyond_equal_standing
    : ∃ standing exposure : Bool → Nat, standing true = standing false ∧ exposure true ≠ exposure false :=
  Aquinas.JusticeAndAccusation.equal_standing_alone_does_not_fix_a_rule_of_reciprocity

/-- II-II.68.4, ad 1. Aquinas cites Aristotle to distinguish voluntary and involuntary harm. Under this qualification the failed accusation alone does not determine reciprocal liability. -/
theorem a_reasonable_involuntary_error_lacks_the_voluntary_injury_presupposed_by_the_historical_reciprocal_sanction
    {C : Type}
    (justifiedMistake intendedHarm liable : C → Prop)
    (accusation : C)
    (reasonableness : justifiedMistake accusation)
    (involuntary : ∀ c, justifiedMistake c → ¬ intendedHarm c)
    (responsibility : ∀ c, liable c → intendedHarm c) :
    ¬ liable accusation := fun h => involuntary accusation reasonableness (responsibility accusation h)

/-- II-II.68.4, ad 2. Aquinas reads Deuteronomy 19 as concerning personal injury and the community. The injured party can remit a private claim without possessing power to release the public one. -/
theorem forgiveness_of_the_injured_persons_claim_and_remission_of_the_public_claim_require_different_authority
    {C : Type}
    (privateClaimReleased competentToRelease lawfulRelease : C → Prop)
    (matter : C)
    (forgiveness : privateClaimReleased matter)
    (publicLimit : ¬ competentToRelease matter)
    (authority : ∀ c, lawfulRelease c → competentToRelease c) :
    privateClaimReleased matter ∧ ¬ lawfulRelease matter := Aquinas.JusticeAndJudicialOffice.forgiving_a_private_injury_does_not_alone_settle_the_public_office privateClaimReleased competentToRelease lawfulRelease matter forgiveness publicLimit authority

/-- II-II.68.4, ad 3. Aquinas distinguishes recompense for intended harm from the infamy attributable to calumnious malice. He further distinguishes factual ill repute from an official legal disability when interpreting Gelasius. -/
theorem repair_for_an_intended_injury_and_a_loss_of_reputation_can_have_distinct_explanatory_grounds
    {S G : Type}
    (ground : S → G)
    (reparation infamy : S)
    (intendedInjury malice : G)
    (first : ground reparation = intendedInjury)
    (second : ground infamy = malice)
    (differentGrounds : intendedInjury ≠ malice) :
    reparation ≠ infamy := fun h => differentGrounds (first.symm.trans ((congrArg ground h).trans second))

end Aquinas.FalseAccusationsFaultAndReciprocalJusticeDisputed
