import Scholasticism.Aquinas.RestitutionJudicialPenaltyAndProspectiveGainDisputed

namespace Aquinas.TheCreditorTheCustodianAndTheirClaimsDisputed

/-- II-II.62.5, arg. 1. The objector again invokes the exceptional deposit. The earlier question of natural right provides the normative inference at the level of obligation. -/
theorem an_immediate_return_that_would_gravely_harm_the_recipient_or_another_is_an_exception_to_an_unrestricted_return_rule
    {A : Type}
    (deposit harmfulReturn dueReturn : A → Prop)
    (exceptional : A)
    (entrusted : deposit exceptional)
    (danger : harmfulReturn exceptional)
    (judgmentRule : ∀ x, harmfulReturn x → ¬ dueReturn x) :
    ¬ (∀ x, deposit x → dueReturn x) := Aquinas.RightLawAndRelationsBetweenPersonsDisputed.an_exception_to_the_ordinary_return_of_a_deposit_can_be_judged_by_a_further_principle_of_justice deposit harmfulReturn dueReturn exceptional entrusted danger judgmentRule

/-- II-II.62.5, arg. 2. The objection supposes a payment in which both giving and receiving are unlawful and adds the premise that the giver has forfeited return. -/
theorem the_simoniacal_transfer_challenges_an_unrestricted_rule_that_the_original_giver_recover_every_payment
    {T : Type}
    (receivedFromGiver giverMayRecover : T → Prop)
    (simoniacalPayment : T)
    (transferred : receivedFromGiver simoniacalPayment)
    (forfeiture : ¬ giverMayRecover simoniacalPayment) :
    ¬ (∀ t, receivedFromGiver t → giverMayRecover t) := fun h => forfeiture (h simoniacalPayment transferred)

/-- II-II.62.5, arg. 3. The objection adduces death, distance and an unknown creditor. The selected inference concerns literal personal delivery to a creditor who cannot be identified. -/
theorem the_impossibility_of_direct_return_to_an_unknown_owner_precludes_an_unrestricted_obligation_of_direct_delivery
    {P : Type}
    (identifiable directReturnPossible directReturnRequired : P → Prop)
    (creditor : P)
    (unknown : ¬ identifiable creditor)
    (delivery : ∀ p, directReturnPossible p → identifiable p)
    (feasibility : ∀ p, directReturnRequired p → directReturnPossible p) :
    ¬ directReturnRequired creditor := fun h => unknown (delivery creditor (feasibility creditor h))

/-- II-II.62.5, arg. 4. The objection appeals to prior benefits of parents without first distinguishing obligations concerning one’s own and another person’s goods. -/
theorem making_the_size_of_a_past_benefit_the_only_rule_for_payment_would_put_a_benefactor_before_the_creditor
    {P : Type}
    (greaterBenefit higherPaymentPriority : P → P → Prop)
    (parent creditor : P)
    (benefaction : greaterBenefit parent creditor)
    (proposedRule : ∀ p q, greaterBenefit p q → higherPaymentPriority p q) :
    higherPaymentPriority parent creditor := proposedRule parent creditor benefaction

/-- II-II.62.5, arg. 5. The objector argues that restoration to an institution puts the goods in the same human hands and so would make no difference under its custody test. -/
theorem the_objection_about_an_ecclesial_administrator_depends_on_equating_custody_with_private_title
    {A H : Type}
    (custodian : A → H)
    (privateTitle : A → H)
    (beforeRepair afterRepair : A)
    (sameCustody : custodian beforeRepair = custodian afterRepair)
    (proposedIdentity : ∀ x y, custodian x = custodian y → privateTitle x = privateTitle y) :
    privateTitle beforeRepair = privateTitle afterRepair := proposedIdentity beforeRepair afterRepair sameCustody

/-- II-II.62.5, s. c.. The contrary cites the teaching on tribute and tax. The preceding account of justice requires the good to reach the person whose due it is. -/
theorem romans_thirteen_identifies_the_proper_recipient_by_whose_due_is_being_paid
    {P G : Type}
    (dueTo deliveredTo : G → P → Prop)
    (rightRecipient : P)
    (goods : G)
    (debt : dueTo goods rightRecipient)
    (fulfillment : ∀ g p, dueTo g p → deliveredTo g p) :
    ∃ p, dueTo goods p ∧ deliveredTo goods p := Aquinas.JusticeAsVirtue.the_relevant_recipient_is_the_person_to_whom_the_thing_is_due dueTo deliveredTo rightRecipient goods debt fulfillment

/-- II-II.62.5, ad 1. Aquinas distinguishes the time of performance from title. A serious danger may suspend immediate delivery while leaving the custodian without a right of appropriation. -/
theorem a_temporary_duty_to_withhold_a_harmful_return_leaves_the_owners_title_intact
    {G : Type}
    (dueLater immediateReturn heldForOwner holderMayAppropriate : G → Prop)
    (deposit : G)
    (qualifiedReturn : dueLater deposit ∧ ¬ immediateReturn deposit)
    (trust : heldForOwner deposit)
    (title : ∀ g, heldForOwner g → ¬ holderMayAppropriate g) :
    dueLater deposit ∧ ¬ immediateReturn deposit ∧ ¬ holderMayAppropriate deposit := ⟨qualifiedReturn.1, qualifiedReturn.2, title deposit trust⟩

/-- II-II.62.5, ad 2. In Aquinas’s simony example the unlawful gift and unlawful receipt generate separate consequences. The distinction from a payment made on account of an unlawful act is background to the selected case. -/
theorem forfeiture_of_the_givers_claim_does_not_entitle_the_recipient_to_retain_a_payment_unlawfully_received
    {T : Type}
    (unlawfulReceipt giverMayRecover receiverMayRetain : T → Prop)
    (payment : T)
    (giving : ¬ giverMayRecover payment)
    (receipt : unlawfulReceipt payment)
    (limit : ∀ t, unlawfulReceipt t → ¬ receiverMayRetain t) :
    ¬ giverMayRecover payment ∧ ¬ receiverMayRetain payment := ⟨giving, limit payment receipt⟩

inductive CreditorCircumstance where
  | knownHeir | unknownAfterInquiry | distantAndReachable | distantAndUnreachable

inductive RestitutionRoute where
  | toSuccessor | almsOnOwnersBehalf | sendToOwner | holdForOwner
  deriving DecidableEq

def appropriateRoute : CreditorCircumstance → RestitutionRoute
  | .knownHeir => .toSuccessor
  | .unknownAfterInquiry => .almsOnOwnersBehalf
  | .distantAndReachable => .sendToOwner
  | .distantAndUnreachable => .holdForOwner

/-- II-II.62.5, ad 3. Giving on the owner's behalf is confined to the appropriate case. -/
theorem an_heir_and_an_unidentified_creditor_have_different_routes_of_restitution :
    appropriateRoute .knownHeir ≠ appropriateRoute .unknownAfterInquiry ∧
    appropriateRoute .distantAndUnreachable ≠ appropriateRoute .unknownAfterInquiry := by decide

/-- II-II.62.5, ad 4. The reply distinguishes one’s own goods from another’s and separately qualifies extreme necessity. The earlier result concerns the ordinary payment under an outstanding title. -/
theorem an_ordinary_gift_of_gratitude_must_respect_the_prior_title_of_the_person_owed_restitution
    {G : Type}
    (owedInRestitution disposableAsOwn ownGift : G → Prop)
    (goods : G)
    (restitution : owedInRestitution goods)
    (title : ∀ g, owedInRestitution g → ¬ disposableAsOwn g)
    (giving : ∀ g, ownGift g → disposableAsOwn g) :
    ¬ ownGift goods := Aquinas.CharityAndAlms.a_prior_claim_of_restitution_excludes_disposal_as_ones_own_alms owedInRestitution disposableAsOwn ownGift goods restitution title giving

/-- II-II.62.5, ad 5. Aquinas distinguishes goods assigned to another office, goods wrongly transferred to private ownership and a change of intention about goods under ecclesial custody. The last case supplies the model. -/
theorem the_same_ecclesial_administrator_can_hold_goods_as_a_private_claimant_or_as_custodian_for_an_institution
    {S P : Type}
    (holder beneficiary : S → P)
    (beforeRepair afterRepair : S)
    (administrator church : P)
    (custody : holder beforeRepair = holder afterRepair)
    (privateClaim : beneficiary beforeRepair = administrator)
    (ecclesialTrust : beneficiary afterRepair = church)
    (distinction : administrator ≠ church) :
    holder beforeRepair = holder afterRepair ∧ beneficiary beforeRepair ≠ beneficiary afterRepair := ⟨custody, fun h => distinction (privateClaim.symm.trans (h.trans ecclesialTrust))⟩

/-- II-II.62.6, arg. 1. The objection views repair solely as transferring the existing excess from the current holder. -/
theorem locating_the_entire_ground_of_restitution_in_present_possession_would_release_a_taker_who_no_longer_holds_the_goods
    {P : Type}
    (holdsGoods liable : P → Prop)
    (originalTaker : P)
    (transfer : ¬ holdsGoods originalTaker)
    (proposedGround : ∀ p, liable p → holdsGoods p) :
    ¬ liable originalTaker := fun h => transfer (proposedGround originalTaker h)

/-- II-II.62.6, arg. 2. The objection treats public self-accusation as a necessary consequence of an otherwise obligatory repair. The theorem isolates that additional premise. -/
theorem the_objection_from_disclosure_requires_restitution_itself_to_entail_disclosure_to_other_people
    {A : Type}
    (repair publicDisclosure required : A → Prop)
    (particularAct : A)
    (publicity : ∀ a, repair a → publicDisclosure a)
    (exclusion : ∀ a, publicDisclosure a → ¬ required a)
    (exampleGiven : repair particularAct) :
    ¬ required particularAct := exclusion particularAct (publicity particularAct exampleGiven)

/-- II-II.62.6, arg. 3. The objection invokes the sufficient payment made by one of several persons. The same shortfall has already been extinguished. -/
theorem an_entirely_repaired_loss_cannot_require_a_second_full_payment_to_the_same_creditor_on_account_of_that_one_loss
    {A : Type}
    (fullyRepaired stillOutstanding furtherPaymentDue : A → Prop)
    (loss : A)
    (settlement : fullyRepaired loss)
    (discharge : ∀ a, fullyRepaired a → ¬ stillOutstanding a)
    (condition : ∀ a, furtherPaymentDue a → stillOutstanding a) :
    ¬ furtherPaymentDue loss := fun h => discharge loss settlement (condition loss h)

/-- II-II.62.6, s. c.. The contrary takes satisfaction as due from the wrongdoer and treats repair of an outstanding loss as a component in the case. -/
theorem the_contrary_assigns_damage_repair_to_the_person_who_caused_the_wrong_as_an_element_of_satisfaction
    {P : Type}
    (causedWrong owesSatisfaction owesRepair : P → Prop)
    (taker : P)
    (fault : causedWrong taker)
    (satisfaction : ∀ p, causedWrong p → owesSatisfaction p)
    (outstandingLoss : ∀ p, owesSatisfaction p → owesRepair p) :
    owesRepair taker := outstandingLoss taker (satisfaction taker fault)

/-- II-II.62.6, ad 1. Aquinas distinguishes the outstanding loss from mere gain and gives the nondiminishing light of one candle as a counterexample to treating all benefit as loss. This proof concerns distinct grounds in the case with a real deprivation. -/
theorem an_innocent_present_holder_and_the_person_who_wrongfully_caused_the_loss_can_have_distinct_grounds_of_liability
    {P : Type}
    (holdsGoods causedWrong owesOnPossession owesOnAction : P → Prop)
    (holder taker : P)
    (custody : holdsGoods holder)
    (wrong : causedWrong taker)
    (title : ∀ p, holdsGoods p → owesOnPossession p)
    (repair : ∀ p, causedWrong p → owesOnAction p) :
    owesOnPossession holder ∧ owesOnAction taker := ⟨title holder custody, repair taker wrong⟩

/-- II-II.62.6, ad 2. Aquinas maintains the duty of restitution and distinguishes sacramental confession from an obligation to accuse oneself publicly. The result preserves that distinction in normative terms. -/
theorem the_duty_to_restore_and_the_question_of_public_self_accusation_have_distinct_objects_in_the_reply
    {P : Type}
    (owesRestitution owesConfession owesPublicAccusation : P → Prop)
    (debtor : P)
    (obligations : owesRestitution debtor ∧ owesConfession debtor)
    (publicity : ¬ owesPublicAccusation debtor) :
    ∃ p, owesRestitution p ∧ owesConfession p ∧ ¬ owesPublicAccusation p := ⟨debtor, obligations.1, obligations.2, publicity⟩

/-- II-II.62.6, ad 3. Restitution to one person does not multiply with the number of liable parties. -/
theorem one_full_repair_leaves_no_further_shortfall_at_the_original_creditor
    (due originallyHeld : Nat) (shortfall : originallyHeld ≤ due) :
    due - (originallyHeld + (due - originallyHeld)) = 0 := by
  have restored := Aquinas.JusticeAndRestitution.restoring_the_shortfall_reestablishes_equality
    due originallyHeld shortfall
  unfold Aquinas.JusticeAndRight.MeetsDue at restored
  omega

end Aquinas.TheCreditorTheCustodianAndTheirClaimsDisputed
