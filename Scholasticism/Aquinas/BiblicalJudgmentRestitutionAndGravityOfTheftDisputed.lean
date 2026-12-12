import Scholasticism.Aquinas.CustodyInjusticeAndTheKindsOfInvoluntarinessDisputed

namespace Aquinas.BiblicalJudgmentRestitutionAndGravityOfTheftDisputed

/-- II-II.66.5, arg. 1. The objector joins Sirach 15, which excludes an impious divine command, to the description in Exodus 12. Calling this act theft as well as commanded would supply a counterexample. -/
theorem sirachs_maxim_and_the_reading_of_exodus_require_a_question_about_the_description_of_the_act
    {A : Type}
    (commanded theft unlawful : A → Prop)
    (exodusEvent : A)
    (sirach : ∀ a, commanded a → ¬ unlawful a)
    (exodus : commanded exodusEvent)
    (disputedDescription : theft exodusEvent) :
    ¬ (∀ a, theft a → unlawful a) := fun h => sirach exodusEvent exodus (h exodusEvent disputedDescription)

/-- II-II.66.5, arg. 2. The objector adduces the jurists’ equitable treatment of a found thing and uses an identification of finding with theft which the reply will qualify. -/
theorem the_finder_objection_turns_on_describing_every_finding_as_an_unjust_appropriation
    {A : Type}
    (finding legitimate theft : A → Prop)
    (caseInPoint : A)
    (witness : finding caseInPoint)
    (jurists : legitimate caseInPoint)
    (proposedIdentification : ∀ a, finding a → theft a) :
    ∃ a, theft a ∧ legitimate a := ⟨caseInPoint, proposedIdentification caseInPoint witness, jurists⟩

/-- II-II.66.5, arg. 3. The objector argues from ownership to the absence of injustice in recovering the thing. The theorem isolates this additional sufficiency premise. -/
theorem the_depositor_objection_assumes_that_ownership_suffices_for_preserving_justice_in_recovery
    {A : Type}
    (ownThing preservesEquality allegedTheft : A → Prop)
    (recovery : A)
    (owner : ownThing recovery)
    (charge : allegedTheft recovery)
    (sufficiency : ∀ a, ownThing a → preservesEquality a) :
    ∃ a, allegedTheft a ∧ preservesEquality a := ⟨recovery, charge, sufficiency recovery owner⟩

/-- II-II.66.5, s. c.. The contrary cites Exodus 20. The prohibition supplies a universal premise and application requires a prior judgment that this act falls under it. -/
theorem the_exodus_prohibition_applies_once_the_act_has_been_classified_as_theft
    {A : Type}
    (theft forbidden : A → Prop)
    (deed : A)
    (decalogue : ∀ a, theft a → forbidden a)
    (classification : theft deed) :
    forbidden deed := decalogue deed classification

/-- II-II.66.5, ad 1. Aquinas reads Exodus 12 with Wisdom 10 as compensation for wrongful affliction, comparing it with an adjudicated award. The theological judgment is an attributed premise about this case. -/
theorem a_compensatory_award_changes_what_is_due_on_aquinass_reading_of_exodus
    {A : Type}
    (awardedAsCompensation dueToRecipient violatesTitle : A → Prop)
    (exodusEvent : A)
    (reading : awardedAsCompensation exodusEvent)
    (judgment : ∀ a, awardedAsCompensation a → dueToRecipient a)
    (theftCondition : ∀ a, violatesTitle a → ¬ dueToRecipient a) :
    ¬ violatesTitle exodusEvent := fun h => theftCondition exodusEvent h (judgment exodusEvent reading)

/-- II-II.66.5, ad 2. One case in the reply to the jurists concerns a recently lost thing taken for return. It has a custodian without the unjust appropriation necessary for theft. The separate cases of an abandoned object and a treasure are distinguished in the reading. -/
theorem receiving_a_found_possession_to_restore_it_to_its_owner_can_be_authorized_custody
    {A : Type}
    (holdsAnothers authorized unjustAppropriation theft : A → Prop)
    (temporaryCustody : A)
    (found : holdsAnothers temporaryCustody)
    (returnToOwner : authorized temporaryCustody)
    (due : ∀ a, authorized a → ¬ unjustAppropriation a)
    (definitionOfTheft : ∀ a, theft a → unjustAppropriation a) :
    holdsAnothers temporaryCustody ∧ ¬ theft temporaryCustody := Aquinas.JusticeAndPossession.receiving_anothers_good_with_authorization_excludes_unjust_appropriation holdsAnothers authorized unjustAppropriation theft temporaryCustody found returnToOwner due definitionOfTheft

/-- II-II.66.5, ad 3. Aquinas distinguishes the innocent depositary’s burden, which calls for relief, from irregular recourse to private judgment, which can violate public justice without creating a debt to the wrongful holder. -/
theorem a_private_title_does_not_settle_which_obligation_is_left_after_an_irregular_recovery
    {A : Type}
    (debtToHolder dutyOfPublicRepair : A → Prop)
    (depositCase disputedTitle : A)
    (indemnity : debtToHolder depositCase)
    (noPrivateDebt : ¬ debtToHolder disputedTitle)
    (publicJustice : dutyOfPublicRepair disputedTitle) :
    debtToHolder depositCase ∧ dutyOfPublicRepair disputedTitle ∧ ¬ (∀ a, dutyOfPublicRepair a → debtToHolder a) := ⟨indemnity, publicJustice, fun h => noPrivateDebt (h disputedTitle publicJustice)⟩

/-- II-II.66.6, arg. 1. Proverbs 6 supplies the objector with a statement about gravity. Its inference to absence of mortal fault requires the description to apply without qualification. -/
theorem the_proverbs_objection_requires_an_unqualified_reading_of_the_description_as_a_small_fault
    {A : Type}
    (grave mortal : A → Prop)
    (theftUnderDiscussion : A)
    (reading : ¬ grave theftUnderDiscussion)
    (criterion : ∀ a, mortal a → grave a) :
    ¬ mortal theftUnderDiscussion := fun h => reading (criterion theftUnderDiscussion h)

/-- II-II.66.6, arg. 2. Exodus 22 specifies five oxen or four sheep per animal. -/
theorem the_exodus_compensation_schedule_distinguishes_oxen_and_sheep_within_financial_reparation
    (count : Nat) (someLoss : 0 < count) :
    4 * count < 5 * count ∧ 5 * count - 4 * count = count := by omega

/-- II-II.66.6, arg. 3. The objector adduces a needle or pen and supposes eternal punishment disproportionate to a small loss. It gives a counterexample if gravity is inferred solely from the general description. -/
theorem a_small_object_gives_the_proportionality_objection_an_instance_without_yet_assessing_intention
    {A : Type}
    (smallLoss deservesEternalPenalty classedAsTheft : A → Prop)
    (pen : A)
    (description : classedAsTheft pen)
    (sizeOfLoss : smallLoss pen)
    (proportionality : ∀ a, smallLoss a → ¬ deservesEternalPenalty a) :
    ¬ (∀ a, classedAsTheft a → deservesEternalPenalty a) := fun h => proportionality pen sizeOfLoss (h pen description)

/-- II-II.66.6, s. c.. The contrary joins the condemnation in Zechariah 5 to the premise that divine condemnation presupposes mortal fault. The consequence depends on that reading of the prophetic judgment. -/
theorem the_zechariah_argument_adds_a_theological_premise_about_the_basis_of_divine_condemnation
    {A : Type}
    (condemned mortal : A → Prop)
    (wrongdoing : A)
    (zechariah : condemned wrongdoing)
    (criterion : ∀ a, condemned a → mortal a) :
    mortal wrongdoing := criterion wrongdoing zechariah

/-- II-II.66.6, ad 1. The reply offers two readings, necessity and comparative gravity. On the comparative reading, a positive degree of fault may be less than a graver comparator. -/
theorem relative_gravity_in_proverbs_is_compatible_with_the_presence_of_a_fault
    {A : Type}
    (gravity : A → Nat)
    (one graver : A)
    (fault : 0 < gravity one)
    (comparison : gravity one < gravity graver) :
    0 < gravity graver ∧ gravity one ≠ 0 := ⟨Nat.lt_trans fault comparison, Nat.ne_of_gt fault⟩

/-- II-II.66.6, ad 2. Aquinas distinguishes the medicinal aim of temporal punishment from divine judgment. A case of grave but reparable damage with a financial remedy defeats the objector’s equation of the two sanctions. -/
theorem a_repairable_injury_explains_why_a_civil_remedy_does_not_settle_spiritual_gravity
    {A : Type}
    (grave repairable financialRemedy capitalPenalty : A → Prop)
    (loss : A)
    (moralGravity : grave loss)
    (repair : repairable loss)
    (ordinarySanction : ∀ a, repairable a → financialRemedy a)
    (distinctSanctions : ∀ a, financialRemedy a → ¬ capitalPenalty a) :
    grave loss ∧ ¬ capitalPenalty loss := ⟨moralGravity, distinctSanctions loss (ordinarySanction loss repair)⟩

/-- II-II.66.6, ad 3. One small loss can involve a reasonable presumption of consent, another deliberate consent to harming a neighbor. The reply refuses to determine gravity by the size of the object alone. -/
theorem equal_small_losses_can_receive_different_moral_judgments_when_the_intentions_differ
    {A : Type}
    (amount : A → Nat)
    (malicious : A → Prop)
    (presumedConsent intendedInjury : A)
    (sameSize : amount presumedConsent = amount intendedInjury)
    (innocentIntention : ¬ malicious presumedConsent)
    (willToHarm : malicious intendedInjury) :
    ¬ (∀ a b, amount a = amount b → (malicious a ↔ malicious b)) := fun h => innocentIntention ((h presumedConsent intendedInjury sameSize).mpr willToHarm)

end Aquinas.BiblicalJudgmentRestitutionAndGravityOfTheftDisputed
