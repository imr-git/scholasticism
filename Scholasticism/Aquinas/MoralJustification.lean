import Scholasticism.Aquinas.MoralCauseOfGrace

namespace Aquinas.MoralJustification

/-- I-II.113.1. A change from injustice ending in justice is named by its attained end. -/
theorem justification_takes_its_name_from_the_terminus_reached
    {C S : Type}
    (origin destination namedFor : C → S)
    (change : C)
    (injustice justice : S)
    (start : origin change = injustice)
    (arrival : destination change = justice)
    (denomination : ∀ c, namedFor c = destination c) :
    origin change = injustice ∧ namedFor change = justice := ⟨start, (denomination change).trans arrival⟩

/-- I-II.113.2. Reconciliation restores in the person the effect of the divine love lost through mortal sin. -/
theorem remission_of_guilt_requires_the_effect_of_renewed_favor
    {A : Type}
    (forgiven reconciled restoredGift infusion : A → Prop)
    (a : A)
    (remission : forgiven a)
    (friendship : ∀ x, forgiven x → reconciled x)
    (effect : ∀ x, reconciled x → restoredGift x)
    (gift : ∀ x, restoredGift x → infusion x) :
    infusion a := gift a (effect a (friendship a remission))

/-- I-II.113.3. God moves a person in a mode suited to the recipient, including the use of free choice where the power can be exercised. -/
theorem a_capable_adult_is_moved_through_free_acceptance
    {A : Type}
    (justified capableFree movedToJustice freeAcceptance : A → Prop)
    (a : A)
    (gift : justified a)
    (capacity : capableFree a)
    (mover : ∀ x, justified x → movedToJustice x)
    (humanMode : ∀ x, movedToJustice x → capableFree x → freeAcceptance x) :
    freeAcceptance a := humanMode a (mover a gift) capacity

/-- I-II.113.4. The initial turning of a capable mind to God presupposes the belief required in Hebrews 11. -/
theorem turning_to_god_requires_the_movement_of_faith
    {A : Type}
    (adultJustified turnsToGod believes : A → Prop)
    (a : A)
    (change : adultJustified a)
    (endOfMotion : ∀ x, adultJustified x → turnsToGod x)
    (approach : ∀ x, turnsToGod x → believes x) :
    believes a := approach a (endOfMotion a change)

/-- I-II.113.5. Movement of free choice away from fault and toward divine justice comprises detestation and desire. -/
theorem a_free_turning_to_justice_includes_leaving_sin
    {A : Type}
    (turns leavesSin seeksJustice detests desires : A → Prop)
    (a : A)
    (conversion : turns a)
    (terms : ∀ x, turns x → leavesSin x ∧ seeksJustice x)
    (aversion : ∀ x, leavesSin x → detests x)
    (attraction : ∀ x, seeksJustice x → desires x) :
    detests a ∧ desires a := ⟨aversion a (terms a conversion).1, attraction a (terms a conversion).2⟩

/-- I-II.113.6. The mover supplies grace, the recipient turns to God and away from sin, and the achieved terminus is remission. -/
theorem the_four_elements_follow_from_mover_recipient_and_terminus
    {A : Type}
    (justification divineMotion freeMotion arrival infusion faith detestation remission : A → Prop)
    (a : A)
    (change : justification a)
    (analysis : ∀ x, justification x → divineMotion x ∧ freeMotion x ∧ arrival x)
    (cause : ∀ x, divineMotion x → infusion x)
    (movement : ∀ x, freeMotion x → faith x ∧ detestation x)
    (terminus : ∀ x, arrival x → remission x) :
    infusion a ∧ faith a ∧ detestation a ∧ remission a := by
  obtain ⟨d, f, r⟩ := analysis a change
  exact ⟨cause a d, (movement a f).1, (movement a f).2, terminus a r⟩

/-- I-II.113.7. Divine power can instantly complete the recipient’s disposition, removing the reason for delay in receiving the form. -/
theorem an_instantaneously_disposed_recipient_can_receive_the_form_at_once
    {A : Type}
    (disposedAtOnce delaysReception instantReception : A → Prop)
    (a : A)
    (divinePower : disposedAtOnce a)
    (readiness : ∀ x, disposedAtOnce x → ¬ delaysReception x)
    (arrival : ∀ x, disposedAtOnce x → ¬ delaysReception x → instantReception x) :
    instantReception a := arrival a divinePower (readiness a divinePower)

inductive Moment where | infusion | faith | detestation | remission deriving DecidableEq
def naturalOrder : Moment → Nat
  | .infusion => 0
  | .faith => 1
  | .detestation => 2
  | .remission => 3

/-- I-II.113.8. An order of natural dependence among four elements
can coexist with their occurrence at a single instant. -/
theorem natural_priority_is_compatible_with_simultaneity (t : Nat) :
    ∃ timeOf : Moment → Nat,
      (∀ m, timeOf m = t) ∧ naturalOrder .infusion < naturalOrder .faith ∧
      naturalOrder .faith < naturalOrder .detestation ∧
      naturalOrder .detestation < naturalOrder .remission :=
  ⟨fun _ => t, fun _ => rfl, by decide, by decide, by decide⟩

/-- I-II.113.9. Justification of a sinner can show greater mercy by the greater distance between the gift and what the recipient antecedently deserved. -/
theorem the_measure_of_mercy_depends_on_the_gift_relative_to_the_recipient
    {G : Type}
    (exceedsDesert greaterMercy : G → G → Prop)
    (justification glorification : G)
    (recipient : exceedsDesert justification glorification)
    (mercy : ∀ x y, exceedsDesert x y → greaterMercy x y) :
    greaterMercy justification glorification := mercy justification glorification recipient

/-- I-II.113.10. The case of Paul adds an extraordinary mode of conversion to the divine agency common to justification. -/
theorem divine_agency_alone_does_not_make_every_conversion_an_extraordinary_miracle
    {A : Type}
    (divinelyMoved extraordinary miraculousMode : A → Prop)
    (paul ordinary : A)
    (common : divinelyMoved paul ∧ divinelyMoved ordinary)
    (exceptional : extraordinary paul ∧ ¬ extraordinary ordinary)
    (mode : ∀ x, extraordinary x → miraculousMode x) :
    miraculousMode paul ∧ ¬ (∀ x, divinelyMoved x → extraordinary x) := ⟨mode paul exceptional.1, fun h => exceptional.2 (h ordinary common.2)⟩

end Aquinas.MoralJustification
