import Scholasticism.Aquinas.JusticeAndProportion

namespace Aquinas.JusticeAndRestitution

/-- II-II.62.1, co. In the same-unit case restitution restores the external equality already defined in the account of right. -/
theorem restoring_the_shortfall_reestablishes_equality
    (due held : Nat) (shortfall : held ≤ due) :
    JusticeAndRight.MeetsDue due (held + (due - held)) := by
  unfold JusticeAndRight.MeetsDue
  omega

/-- II-II.62.2, co.. If the shortfall remains unremedied, then preservation of justice, which Aquinas takes as necessary for salvation, has not been satisfied in this matter. -/
theorem an_outstanding_unjust_deprivation_conflicts_with_preserving_justice
    {S : Type}
    (unresolvedWrong preservedJustice meetsRequirement : S → Prop)
    (state : S)
    (deprivation : unresolvedWrong state)
    (equality : ∀ s, unresolvedWrong s → ¬ preservedJustice s)
    (necessity : ∀ s, meetsRequirement s → preservedJustice s) :
    ¬ meetsRequirement state := fun h => equality state deprivation (necessity state h)

/-- II-II.62.3, co. The sum needed to restore equality is unique; a distinct penalty would need a further ground. -/
theorem repair_of_a_fixed_shortfall_determines_the_restitution_before_any_penalty
    (due held paid : Nat) (shortfall : held ≤ due)
    (repaired : JusticeAndRight.MeetsDue due (held + paid)) :
    paid = due - held := by
  have equalTotals := JusticeAndRight.two_equal_performances_of_one_debt_have_the_same_external_measure
    due (held + paid) (held + (due - held)) repaired
    (restoring_the_shortfall_reestablishes_equality due held shortfall)
  omega

/-- II-II.62.4, co.. A potential future profit can fail to occur under circumstances consistent with the original prospect, so it cannot be valued as an already held sum on that ground alone. -/
theorem an_uncertain_gain_need_not_have_the_value_of_actual_possession
    {S : Type}
    (opportunity paysOut : S → Prop)
    (contingency : S)
    (prospect : opportunity contingency)
    (failure : ¬ paysOut contingency) :
    ¬ (∀ s, opportunity s → paysOut s) := fun h => failure (h contingency prospect)

/-- II-II.62.5, co.. An equal expenditure by the wrongdoer fails to repair a specific person’s loss when the payment reaches a different recipient. -/
theorem restitution_to_an_unrelated_person_can_leave_the_injured_party_short
    {P : Type}
    (injured paid : P → Prop)
    (creditor thirdParty : P)
    (loss : injured creditor)
    (unrelatedPayment : paid thirdParty)
    (stillUnpaid : ¬ paid creditor) :
    (∃ p, paid p) ∧ ¬ (∀ p, injured p → paid p) := ⟨⟨thirdParty, unrelatedPayment⟩, fun h => stillUnpaid (h creditor loss)⟩

/-- II-II.62.6, co.. A holder may owe return while still holding another’s thing even though accepting its custody was no wrong. -/
theorem innocent_receipt_and_continuing_possession_are_distinct_grounds
    {P : Type}
    (holdsAnother wronglyReceived owesReturn : P → Prop)
    (depositary : P)
    (custody : holdsAnother depositary)
    (service : ¬ wronglyReceived depositary)
    (title : ∀ p, holdsAnother p → owesReturn p) :
    owesReturn depositary ∧ ¬ wronglyReceived depositary := ⟨title depositary custody, service⟩

/-- II-II.62.7, co.. Aquinas conditions this ground of restitution on whether the required causal contribution to the unjust taking occurred. -/
theorem mere_advice_does_not_supply_effective_causation_in_every_case
    {P : Type}
    (advised effectivelyCaused owesOnCausalGround : P → Prop)
    (person : P)
    (speech : advised person)
    (noEffect : ¬ effectivelyCaused person)
    (liability : ∀ p, owesOnCausalGround p → effectivelyCaused p) :
    advised person ∧ ¬ owesOnCausalGround person := ⟨speech, fun h => noEffect (liability person h)⟩

/-- II-II.62.8, co.. An owner who has neither recovered the thing nor agreed to a delay remains excluded from its use in the case Aquinas describes. -/
theorem delay_without_the_owners_consent_can_continue_a_deprivation
    {G : Type}
    (returnDue returned authorizedDelay justifiedRetention : G → Prop)
    (thing : G)
    (debt : returnDue thing)
    (noReturn : ¬ returned thing)
    (noExtension : ¬ authorizedDelay thing)
    (remedy : ∀ g, returnDue g → justifiedRetention g → returned g ∨ authorizedDelay g) :
    ¬ justifiedRetention thing := fun h => (remedy thing debt h).elim noReturn noExtension

end Aquinas.JusticeAndRestitution
