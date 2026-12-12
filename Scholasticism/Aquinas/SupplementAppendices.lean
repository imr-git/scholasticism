import Scholasticism.Aquinas.SupplementLastThings
import Scholasticism.Aquinas.InheritedLoss

namespace Aquinas.Supplement

/-- ST App. 1.1. The two bounds on a posthumous purification. -/
theorem a_remaining_debt_in_someone_destined_for_glory_requires_an_intermediate_purification
    (E : Type)
    (soul : E)
    (diesInCharity outstandingDebt receivedAtOnce neverPurified : E → Prop)
    (charity : diesInCharity soul)
    (debt : outstandingDebt soul)
    (purity : ∀ x, outstandingDebt x → ¬ receivedAtOnce x)
    (destiny : ∀ x, diesInCharity x → outstandingDebt x → ¬ neverPurified x)
    : ¬ receivedAtOnce soul ∧ ¬ neverPurified soul := ⟨purity soul debt, destiny soul charity debt⟩

/-- ST App. 1.1. A scriptural argument from prayers for the dead. -/
theorem prayer_for_releasable_deceased_points_beyond_the_two_extreme_states
    (E : Type)
    (departed : E)
    (needsRemission canReceive blessed damned : E → Prop)
    (need : needsRemission departed)
    (relief : canReceive departed)
    (fullness : ∀ x, blessed x → ¬ needsRemission x)
    (finality : ∀ x, damned x → ¬ canReceive x)
    : ¬ blessed departed ∧ ¬ damned departed := ⟨fun h => fullness departed h need, fun h => finality departed h relief⟩

/-- ST App. 1.2. Ordinary and exceptional places. -/
theorem an_extraordinary_location_prevents_uniqueness_under_an_ordinary_location_rule
    (E F : Type)
    (first second : E)
    (ordinary elsewhere : F)
    (assigned : E → F → Prop)
    (commonCase : assigned first ordinary)
    (dispensation : assigned second elsewhere)
    (different : elsewhere ≠ ordinary)
    : (∃ x, assigned x ordinary) ∧ (∃ y place, assigned y place ∧ place ≠ ordinary) := ⟨⟨first, commonCase⟩, ⟨second, elsewhere, dispensation, different⟩⟩

/-- ST App. 1.3. The pain of delayed vision. -/
theorem strength_of_desire_enters_the_comparison_of_pain_due_to_delay
    (E : Type)
    (present departed : E)
    (desire painOfDelay : E → Nat)
    (stronger : desire present < desire departed)
    (relation : ∀ x y, desire x < desire y → painOfDelay x < painOfDelay y)
    : painOfDelay present < painOfDelay departed := relation present departed stronger

/-- ST App. 1.4. Two respects of willing a penalty. -/
theorem conditional_acceptance_of_purification_is_compatible_with_aversion_to_pain
    (E : Type)
    (penalty : E)
    (acceptsForEnd desiredInItself : E → Prop)
    (purification : acceptsForEnd penalty)
    (pain : ¬ desiredInItself penalty)
    : ¬ (∀ x, acceptsForEnd x → desiredInItself x) := fun h => pain (h penalty purification)

/-- ST App. 1.5. The cause of purification. -/
theorem accompaniment_is_distinct_from_causation_of_purification
    (E : Type)
    (spirit : E)
    (accompanies inflictsPurification : E → Prop)
    (presence : accompanies spirit)
    (divineJusticeAlone : ¬ inflictsPurification spirit)
    : ¬ (∀ x, accompanies x → inflictsPurification x) := fun h => divineJusticeAlone (h spirit presence)

/-- ST App. 1.6. Venial fault and its remission. -/
theorem dying_in_grace_does_not_logically_exclude_a_remaining_venial_attachment
    (E : Type)
    (person : E)
    (diesInGrace venialAttachment purifiableLater : E → Prop)
    (grace : diesInGrace person)
    (residual : venialAttachment person)
    (purification : ∀ x, diesInGrace x → venialAttachment x → purifiableLater x)
    : purifiableLater person ∧ ¬ (∀ x, diesInGrace x → ¬ venialAttachment x) := ⟨purification person grace residual, fun h => h person grace residual⟩

/-- ST App. 1.7. Penal liability as an unpaid debt. -/
theorem full_payment_of_a_penal_debt_leaves_no_unpaid_amount
    (owed paid : Nat)
    (satisfaction : paid = owed)
    : owed - paid = 0 := by
  rw [satisfaction, Nat.sub_self]

/-- ST App. 1.8. Unequal duration of purification. -/
theorem greater_attachment_gives_a_later_release_under_the_stated_rate_principle
    (E : Type)
    (first second : E)
    (attachment duration : E → Nat)
    (difference : attachment first < attachment second)
    (slower : ∀ x y, attachment x < attachment y → duration x < duration y)
    : duration first < duration second := slower first second difference

/-- ST App. 2.1. Naming a penalty. -/
theorem the_word_for_punishment_can_designate_loss_without_sensible_torment
    (E : Type)
    (penalty : E)
    (calledPunishment lossOfVision sensible : E → Prop)
    (word : calledPunishment penalty)
    (loss : lossOfVision penalty)
    (interpretation : ∀ x, lossOfVision x → ¬ sensible x)
    : calledPunishment penalty ∧ ¬ sensible penalty := ⟨word, interpretation penalty loss⟩

/-- ST App. 2.1. Fault, voluntariness and duration. -/
theorem the_comparison_of_voluntariness_does_not_follow_from_duration_of_penalty
    (E : Type)
    (original venial : E)
    (voluntaryDegree duration : E → Nat)
    (origin : voluntaryDegree original < voluntaryDegree venial)
    (durationReversed : duration venial < duration original)
    : ¬ (∀ x y, duration x < duration y → voluntaryDegree x < voluntaryDegree y) := fun h => Nat.lt_asymm origin (h venial original durationReversed)

/-- ST App. 2.1. Natural suffering and judicial attribution. -/
theorem an_earthly_natural_cause_does_not_establish_a_posthumous_judicial_penalty
    (E : Type)
    (child : E)
    (suffersByNaturalCause liableByJudicialOrder : E → Prop)
    (beforeDeath : suffersByNaturalCause child)
    (judicialPremise : ¬ liableByJudicialOrder child)
    : ¬ (∀ x, suffersByNaturalCause x → liableByJudicialOrder x) := fun h => judicialPremise (h child beforeDeath)

/-- ST App. 2.1. Habitual concupiscence and an actual pleasure. -/
theorem a_habitual_disposition_without_actual_pleasure_fails_the_proposed_basis_for_sensible_penalty
    (E : Type)
    (disposition : E)
    (actualPleasure incursSensiblePenalty : E → Prop)
    (habit : ¬ actualPleasure disposition)
    (proportionality : ∀ x, incursSensiblePenalty x → actualPleasure x)
    : ¬ incursSensiblePenalty disposition := fun h => habit (proportionality disposition h)

/-- ST App. 2.1. The first contrary authority and the comparative measure. -/
theorem the_mildest_penalty_cannot_be_the_gravest_on_the_same_scale
    (mild gravest : Nat)
    (order : mild < gravest)
    : mild ≠ gravest := Nat.ne_of_lt order

/-- ST App. 2.2. Comparing loss with the adult’s case. -/
theorem the_loss_case_of_an_adult_with_personal_aptitude_does_not_transfer_to_the_child
    (E : Type)
    (adult child : E)
    (hasPersonalAptitude : E → Prop)
    (freeChoice : hasPersonalAptitude adult)
    (premiseOfAppendix : ¬ hasPersonalAptitude child)
    : ¬ (∀ x y, hasPersonalAptitude x → hasPersonalAptitude y) := fun h => premiseOfAppendix (h adult child freeChoice)

/-- ST App. 2.2. A wish and a complete act of willing. -/
theorem a_conditional_wish_does_not_supply_the_complete_volition_presupposed_by_grief
    (E : Type)
    (good : E)
    (wishedConditionally withinAptitude completelyWilled : E → Prop)
    (wish : wishedConditionally good)
    (beyond : ¬ withinAptitude good)
    (requirement : ∀ x, completelyWilled x → withinAptitude x)
    : wishedConditionally good ∧ ¬ completelyWilled good := ⟨wish, fun h => beyond (requirement good h)⟩

/-- ST App. 2.2. The analogy with inheritance or bodily members. -/
theorem loss_of_a_naturally_due_good_differs_from_loss_of_a_gratuitous_end
    (E : Type)
    (patrimony vision : E)
    (naturallyDue : E → Prop)
    (inheritance : naturallyDue patrimony)
    (gratuity : ¬ naturallyDue vision)
    : patrimony ≠ vision := fun h => gratuity (h ▸ inheritance)

/-- ST App. 2.2. Superabundance and the failure of a symmetrical analogy. -/
theorem the_grace_of_christ_and_the_loss_through_adam_need_not_be_equal_in_measure
    (gift loss : Nat)
    (superabundance : loss < gift)
    : gift ≠ loss := (Nat.ne_of_lt superabundance).symm

/-- ST App. 2.2. The first contrary argument on interior grief. -/
theorem the_two_branches_of_interior_grief_require_distinct_unaccepted_consequences
    (E : Type)
    (child : E)
    (grievesAtFault grievesAtPenalty remorse opposesJustice : E → Prop)
    (faultCase : ∀ x, grievesAtFault x → remorse x)
    (penaltyCase : ∀ x, grievesAtPenalty x → opposesJustice x)
    (mildness : ¬ remorse child)
    (rectitude : ¬ opposesJustice child)
    : ¬ (grievesAtFault child ∨ grievesAtPenalty child) := fun h => h.elim (fun a => mildness (faultCase child a)) (fun a => rectitude (penaltyCase child a))

/-- ST App. 2.2. Right reason and what could not be avoided. -/
theorem unavoidable_loss_and_rectitude_supply_the_second_contrary_argument
    (E : Type)
    (child : E)
    (couldAvoidLoss rightReason troubledByUnavoidableLoss : E → Prop)
    (unavoidable : ¬ couldAvoidLoss child)
    (rectitude : rightReason child)
    (stoicPremise : ∀ x, rightReason x → ¬ couldAvoidLoss x → ¬ troubledByUnavoidableLoss x)
    : ¬ troubledByUnavoidableLoss child := stoicPremise child rectitude unavoidable

end Aquinas.Supplement
