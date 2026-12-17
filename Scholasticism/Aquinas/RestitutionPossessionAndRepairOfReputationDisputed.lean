import Scholasticism.Aquinas.CommonMatterAndCommensurationInExchangeDisputed
import Scholasticism.Aquinas.JusticeAndRestitution

namespace Aquinas.RestitutionPossessionAndRepairOfReputationDisputed

/-- II-II.62.1, arg. 1. The objection takes a transfer described as restitution despite the absence of any present obligation and appeals to the matter of justice. -/
theorem a_return_called_restitution_without_a_present_due_would_challenge_inclusion_of_every_named_return_under_justice
    {A : Type}
    (calledRestitution settlesDue : A → Prop)
    (transfer : A)
    (usage : calledRestitution transfer)
    (noDebt : ¬ settlesDue transfer) :
    ¬ (∀ a, calledRestitution a → settlesDue a) := fun h => noDebt (h transfer usage)

/-- II-II.62.1, arg. 2. The objector understands restitution as restoring the very action or passion which has already passed. -/
theorem requiring_identity_of_a_present_action_with_a_past_action_would_make_restitution_impossible_for_transient_deeds
    {E : Type}
    (passed present literallyRestorable : E → Prop)
    (pastEvent : E)
    (history : passed pastEvent)
    (temporalDistinction : ∀ e, passed e → ¬ present e)
    (proposedCondition : ∀ e, literallyRestorable e → present e) :
    ¬ literallyRestorable pastEvent := fun h => temporalDistinction pastEvent history (proposedCondition pastEvent h)

/-- II-II.62.1, arg. 3. The objection adduces the official who allocated less than a person’s share, showing that a distributive failure can occasion repair. -/
theorem an_initial_underallocation_can_give_rise_to_restitution_although_the_original_task_was_distributive
    {A : Type}
    (distributive shortfall requiresRepair : A → Prop)
    (allotment : A)
    (origin : distributive allotment ∧ shortfall allotment)
    (liability : ∀ a, shortfall a → requiresRepair a) :
    distributive allotment ∧ requiresRepair allotment := ⟨origin.1, liability allotment origin.2⟩

/-- II-II.62.1, s. c.. The contrary classifies restoration by its opposition to the original removal and its reference to repairing an interpersonal inequality. -/
theorem restoring_anothers_holding_opposes_its_wrongful_removal_within_the_same_interpersonal_exchange
    {A : Type}
    (removal : A → Prop)
    (repairs : A → A → Prop)
    (inExchange : A → Prop)
    (loss repair : A)
    (wrong : removal loss)
    (remedy : repairs repair loss)
    (classification : ∀ a b, removal b → repairs a b → inExchange a) :
    inExchange repair := classification repair loss wrong remedy

/-- II-II.62.1, ad 1. Aquinas distinguishes numerical identity of an object from current title to it. Returning such a thing without a present debt may be a new gift. -/
theorem returning_a_formerly_owned_thing_differs_from_restitution_if_the_former_owner_has_no_present_claim
    {P G : Type}
    (formerlyOwned currentClaim restitutedTo : P → G → Prop)
    (person : P)
    (item : G)
    (history : formerlyOwned person item)
    (changedTitle : ¬ currentClaim person item)
    (formalCondition : ∀ p g, restitutedTo p g → currentClaim p g) :
    formerlyOwned person item ∧ ¬ restitutedTo person item := ⟨history, fun h => changedTitle (formalCondition person item h)⟩

/-- II-II.62.1, ad 2. Aquinas extends the name restitution from a persisting object to the persisting bodily or reputational effect of an event that has passed. -/
theorem a_transient_wrong_can_leave_a_present_effect_to_which_restitution_can_be_addressed
    {E F : Type}
    (persistsAsEvent : E → Prop)
    (effectOf : E → F)
    (persistsAsEffect repairable : F → Prop)
    (pastEvent : E)
    (passing : ¬ persistsAsEvent pastEvent)
    (consequence : persistsAsEffect (effectOf pastEvent))
    (remedy : ∀ f, persistsAsEffect f → repairable f) :
    ¬ persistsAsEvent pastEvent ∧ repairable (effectOf pastEvent) := ⟨passing, remedy (effectOf pastEvent) consequence⟩

/-- II-II.62.1, ad 3. A previously fixed distributive share becomes the due in a commutative repair. -/
theorem repairing_an_underallocation_uses_the_difference_between_the_due_share_and_the_share_received
    (share received : Nat) (underallocation : received ≤ share) :
    Aquinas.JusticeAndRight.MeetsDue share (received + (share - received)) :=
  Aquinas.JusticeAndRestitution.restoring_the_shortfall_reestablishes_equality share received underallocation

/-- II-II.62.2, arg. 1. The objection combines a loss lacking an equivalent with the principle that salvation cannot require an impossibility. -/
theorem if_salvation_required_literal_replacement_of_every_lost_good_an_irreplaceable_loss_would_make_the_condition_impossible
    {L : Type}
    (literallyReplaceable requiredInKind : L → Prop)
    (loss : L)
    (irreversibility : ¬ literallyReplaceable loss)
    (possibility : ∀ l, requiredInKind l → literallyReplaceable l) :
    ¬ requiredInKind loss := fun h => irreversibility (possibility loss h)

/-- II-II.62.2, arg. 2. The objection considers a reputational loss through true speech. It supposes repair could occur only by falsely denying what one had said. -/
theorem requiring_a_false_retraction_to_repair_even_true_information_would_conflict_with_the_obligation_of_truth
    {A : Type}
    (repairsReputation lies permitted : A → Prop)
    (proposedRetraction : A)
    (exclusiveMeans : ∀ a, repairsReputation a → lies a)
    (truthfulness : ∀ a, permitted a → ¬ lies a)
    (permission : permitted proposedRetraction) :
    ¬ repairsReputation proposedRetraction := fun h => truthfulness proposedRetraction permission (exclusiveMeans proposedRetraction h)

/-- II-II.62.2, arg. 3. The objection moves from the irreversibility of the past to the alleged impossibility of restoring the honor affected. -/
theorem the_impossibility_of_erasing_past_insult_would_preclude_repair_if_repair_required_undoing_the_event
    {E : Type}
    (canUndo canRepairHonor : E → Prop)
    (insult : E)
    (past : ¬ canUndo insult)
    (proposedIdentity : ∀ e, canRepairHonor e → canUndo e) :
    ¬ canRepairHonor insult := fun h => past (proposedIdentity insult h)

/-- II-II.62.2, arg. 4. The objector assimilates preventing acquisition to taking an existing possession. The example concerns a prospective ecclesial benefice. -/
theorem a_prospective_benefice_can_be_obstructed_while_its_conferral_was_still_uncertain
    {S : Type}
    (opportunity paysOut : S → Prop)
    (contingency : S)
    (prospect : opportunity contingency)
    (failure : ¬ paysOut contingency) :
    ¬ (∀ s, opportunity s → paysOut s) := Aquinas.JusticeAndRestitution.an_uncertain_gain_need_not_have_the_value_of_actual_possession opportunity paysOut contingency prospect failure

/-- II-II.62.2, s. c.. The contrary cites Augustine. The formalization infers failure of the stated condition in a case where owed restoration remains possible and outstanding. -/
theorem augustines_condition_for_remission_applies_where_an_outstanding_unjust_deprivation_remains_unrepaired
    {S : Type}
    (unrepaired remitted : S → Prop)
    (caseInPoint : S)
    (outstanding : unrepaired caseInPoint)
    (augustine : ∀ s, remitted s → ¬ unrepaired s) :
    ¬ remitted caseInPoint := fun h => augustine caseInPoint h outstanding

/-- II-II.62.2, ad 1. Aquinas distinguishes an equivalent from the compensation possible in a case of irreparable loss and leaves assessment to prudential judgment. -/
theorem the_absence_of_an_exact_equivalent_can_leave_a_feasible_alternative_reparation_available
    {A : Type}
    (equivalent fitting feasible : A → Prop)
    (remedy : A)
    (irreparable : ∀ a, ¬ equivalent a)
    (qualifiedAssessment : fitting remedy ∧ feasible remedy) :
    ∃ a, fitting a ∧ feasible a ∧ ¬ equivalent a := ⟨remedy, qualifiedAssessment.1, qualifiedAssessment.2, irreparable remedy⟩

inductive ReputationalReport where
  | trueAndJust | falseAndUnjust | trueButUnjust

inductive ReputationalRemedy where
  | noneOnThisGround | acknowledgeFalsehood | acknowledgeWrongfulDisclosure
  deriving DecidableEq

def remedyForReport : ReputationalReport → ReputationalRemedy
  | .trueAndJust => .noneOnThisGround
  | .falseAndUnjust => .acknowledgeFalsehood
  | .trueButUnjust => .acknowledgeWrongfulDisclosure

/-- II-II.62.2, ad 2. A true statement can require repair without requiring a false retraction. -/
theorem only_a_false_accusation_calls_for_retracting_untruth_while_unjust_true_speech_calls_for_truthful_repair :
    remedyForReport .trueButUnjust ≠ .acknowledgeFalsehood ∧
    remedyForReport .trueButUnjust ≠ .noneOnThisGround ∧
    remedyForReport .falseAndUnjust = .acknowledgeFalsehood := by decide

/-- II-II.62.2, ad 3. The reply applies the earlier distinction between the historical event and its effect on the person’s honor in others’ judgment. -/
theorem a_later_expression_of_respect_can_repair_a_reputational_effect_without_erasing_the_original_insult
    {T : Type}
    (pastInsultOccurred honorRepaired : T → Prop)
    (beforeRepair afterRepair : T)
    (history : pastInsultOccurred beforeRepair ∧ pastInsultOccurred afterRepair)
    (changeInEffect : ¬ honorRepaired beforeRepair ∧ honorRepaired afterRepair) :
    pastInsultOccurred afterRepair ∧ honorRepaired afterRepair ∧ beforeRepair ≠ afterRepair := ⟨history.2, changeInEffect.2, fun h => changeInEffect.1 (h ▸ changeInEffect.2)⟩

/-- II-II.62.2, ad 4. Aquinas distinguishes a just recommendation, a wrongful obstruction before confirmation and wrongful cancellation after confirmation. The selected argument compares the latter two under differing title. -/
theorem a_confirmed_appointment_and_an_unsettled_prospect_can_have_different_grounds_for_restitution
    {C : Type}
    (confirmed equalRepair partialReparation : C → Prop)
    (settled prospective : C)
    (status : confirmed settled ∧ ¬ confirmed prospective)
    (cancellation : ∀ c, confirmed c → equalRepair c)
    (obstruction : partialReparation prospective ∧ ¬ equalRepair prospective) :
    equalRepair settled ∧ partialReparation prospective ∧ ¬ equalRepair prospective := ⟨cancellation settled status.1, obstruction⟩

end Aquinas.RestitutionPossessionAndRepairOfReputationDisputed
