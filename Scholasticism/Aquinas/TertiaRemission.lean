import Scholasticism.Aquinas.TertiaPenanceAndVirtue

namespace Aquinas.Tertia

/-- ST III.86.1. The range of possible remission. -/
theorem remissibility_follows_from_the_possibility_of_repentance_and_the_sufficiency_of_the_passion
    (E : Type)
    (faultOfWayfarer canRepent efficacySuffices remissible : E → Prop)
    (freedom : ∀ x, faultOfWayfarer x → canRepent x)
    (passion : ∀ x, faultOfWayfarer x → efficacySuffices x)
    (alternatives : ∀ x, ¬ remissible x → ¬ canRepent x ∨ ¬ efficacySuffices x)
    : ∀ x, faultOfWayfarer x → remissible x := by
  intro x hx
  apply Classical.byContradiction
  intro h
  rcases alternatives x h with hf | hp
  · exact hf (freedom x hx)
  · exact hp (passion x hx)

/-- ST III.86.2. The minimum act of conversion. -/
theorem forgiveness_of_deliberate_mortal_sin_requires_a_changed_will
    (E : Type)
    (person : E)
    (forgiven restoredFriendship nowRejectsFault penitentialAct : E → Prop)
    (pardon : forgiven person)
    (restoration : ∀ x, forgiven x → restoredFriendship x)
    (conversion : ∀ x, restoredFriendship x → nowRejectsFault x)
    (virtue : ∀ x, nowRejectsFault x → penitentialAct x)
    : penitentialAct person := virtue person (conversion person (restoration person pardon))

/-- ST III.86.3. Why remission cannot partition mortal faults. -/
theorem remission_by_grace_excludes_retaining_another_mortal_fault_in_the_same_subject
    (E F : Type)
    (person : E)
    (first second : F)
    (remitted remainsMortal : E → F → Prop)
    (inGrace : E → Prop)
    (firstRemitted : remitted person first)
    (dependence : ∀ x z, remitted x z → inGrace x)
    (incompatibility : ∀ x z, remainsMortal x z → ¬ inGrace x)
    : ¬ remainsMortal person second := fun h => incompatibility person second h (dependence person first firstRemitted)

/-- ST III.86.4. Two grounds of liability. -/
theorem reconciliation_can_end_eternal_liability_while_a_temporal_debt_remains
    (E : Type)
    (person : E)
    (reunited eternallyLiable temporallyLiable : E → Prop)
    (grace : reunited person)
    (privationEnds : ∀ x, reunited x → ¬ eternallyLiable x)
    (remainingDebt : temporallyLiable person)
    : ¬ eternallyLiable person ∧ temporallyLiable person := ⟨privationEnds person grace, remainingDebt⟩

/-- ST III.86.5. The remnants of sin. -/
theorem withdrawal_of_a_ruling_habit_does_not_entail_removal_of_every_remaining_disposition
    (E : Type)
    (person : E)
    (faultDominates retainsTrace forgiven : E → Prop)
    (grace : forgiven person)
    (endOfRule : ∀ x, forgiven x → ¬ faultDominates x)
    (lingeringInclination : retainsTrace person)
    : retainsTrace person ∧ ¬ faultDominates person := ⟨lingeringInclination, endOfRule person grace⟩

/-- ST III.86.6. Virtue and sacrament in one remission. -/
theorem penitential_agency_can_include_the_penitents_matter_and_the_ministers_completing_act
    (E F : Type)
    (penitentialAct absolution : E)
    (pardon : F)
    (materialContribution completingContribution : E → F → Prop)
    (virtue : materialContribution penitentialAct pardon)
    (keys : completingContribution absolution pardon)
    : ∃ x y, materialContribution x pardon ∧ completingContribution y pardon := ⟨penitentialAct, absolution, virtue, keys⟩

/-- ST III.87.1. Implicit repentance for venial faults. -/
theorem rejection_included_in_a_general_movement_of_charity_need_not_be_explicit_recollection
    (E F : Type)
    (person : E)
    (fault : F)
    (explicitlyRecalls implicitlyRejects : E → F → Prop)
    (ferventCharity : E → Prop)
    (movement : ferventCharity person)
    (scope : ∀ z, ferventCharity person → implicitlyRejects person z)
    (overlooked : ¬ explicitlyRecalls person fault)
    : implicitlyRejects person fault ∧ ¬ explicitlyRecalls person fault := ⟨scope fault movement, overlooked⟩

/-- ST III.87.2. Venial sin and habitual grace. -/
theorem an_act_of_existing_charity_can_remove_a_venial_obstacle_without_a_new_infusion
    (E : Type)
    (person : E)
    (actsInCharity undoesDisorderedAttachment requiresNewInfusion : E → Prop)
    (actOfLove : actsInCharity person)
    (opposition : ∀ x, actsInCharity x → undoesDisorderedAttachment x)
    (existingHabit : ¬ requiresNewInfusion person)
    : undoesDisorderedAttachment person ∧ ¬ requiresNewInfusion person := ⟨opposition person actOfLove, existingHabit⟩

/-- ST III.87.3. Three routes associated with remission. -/
theorem explicit_detestation_and_fervent_reverence_can_reach_the_same_penitential_condition
    (E : Type)
    (explicitlyDetests ferventlyReveres rejectsFault : E → Prop)
    (explicitRoute : ∀ x, explicitlyDetests x → rejectsFault x)
    (implicitRoute : ∀ x, ferventlyReveres x → rejectsFault x)
    : ∀ x, explicitlyDetests x ∨ ferventlyReveres x → rejectsFault x := fun x h => h.elim (explicitRoute x) (implicitRoute x)

/-- ST III.87.4. A common requirement for pardon. -/
theorem an_unremitted_mortal_fault_excludes_the_grace_required_for_remission_of_a_venial_fault
    (E : Type)
    (person : E)
    (mortalFaultRemains hasGrace venialFaultRemitted : E → Prop)
    (obstacle : mortalFaultRemains person)
    (incompatibility : ∀ x, mortalFaultRemains x → ¬ hasGrace x)
    (remission : ∀ x, venialFaultRemitted x → hasGrace x)
    : ¬ venialFaultRemitted person := fun h => incompatibility person obstacle (remission person h)

/-- ST III.88.1. In what sense forgiven sins can return. -/
theorem a_new_fault_can_reintroduce_liability_without_undoing_the_historical_pardon
    (E : Type)
    (laterAct : E)
    (addsIngratitude incursNewLiability cancelsEarlierPardon : E → Prop)
    (ingratitude : addsIngratitude laterAct)
    (consequence : ∀ x, addsIngratitude x → incursNewLiability x)
    (earlierActComplete : ¬ cancelsEarlierPardon laterAct)
    : incursNewLiability laterAct ∧ ¬ cancelsEarlierPardon laterAct := ⟨consequence laterAct ingratitude, earlierActComplete⟩

/-- ST III.88.2. General ingratitude and its special instances. -/
theorem refusal_to_forgive_can_oppose_both_a_benefit_and_the_specific_form_of_that_benefit
    (E : Type)
    (refusal : E)
    (opposesForm opposesBenefit aggravates : E → Prop)
    (parallelDebt : opposesForm refusal)
    (specialCase : ∀ x, opposesForm x → opposesBenefit x)
    (ingratitude : ∀ x, opposesBenefit x → aggravates x)
    : opposesForm refusal ∧ aggravates refusal := ⟨parallelDebt, ingratitude refusal (specialCase refusal parallelDebt)⟩

/-- ST III.88.3. The measure of revived liability. -/
theorem the_measure_of_later_ingratitude_need_not_equal_the_entire_earlier_debt
    (earlierDebt laterAggravation : Nat)
    (differentGravity : laterAggravation < earlierDebt)
    : laterAggravation ≠ earlierDebt := Nat.ne_of_lt differentGravity

/-- ST III.88.4. Circumstance and special sin. -/
theorem a_general_circumstance_of_ingratitude_need_not_be_a_separately_intended_contempt
    (E : Type)
    (laterSin : E)
    (afterBenefit specificallyIntendsContempt generalIngratitude distinctIngratitude : E → Prop)
    (benefit : afterBenefit laterSin)
    (attendsToOtherEnd : ¬ specificallyIntendsContempt laterSin)
    (generalRule : ∀ x, afterBenefit x → generalIngratitude x)
    (specialRule : ∀ x, distinctIngratitude x → specificallyIntendsContempt x)
    : generalIngratitude laterSin ∧ ¬ distinctIngratitude laterSin := ⟨generalRule laterSin benefit, fun h => attendsToOtherEnd (specialRule laterSin h)⟩

end Aquinas.Tertia
