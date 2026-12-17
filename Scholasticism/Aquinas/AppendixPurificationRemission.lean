import Scholasticism.Aquinas.AppendixPurificationMeasure

namespace Aquinas.Supplement

/-- ST App. 1.6. The scope of the gloss on First John (objection 1). -/
theorem an_unrestricted_reading_of_the_gloss_would_exclude_later_forgiveness_of_any_uncorrected_fault
    (E : Type)
    (venial : E)
    (correctedBefore remittedAfter : E → Prop)
    (unfinished : ¬ correctedBefore venial)
    (glossUnrestricted : ∀ x, remittedAfter x → correctedBefore x)
    : ¬ remittedAfter venial := fun h => unfinished (glossUnrestricted venial h)

/-- ST App. 1.6. A disputed reciprocity (objection 2). -/
theorem the_objection_treats_capacity_for_new_fault_and_for_release_from_an_old_fault_as_reciprocal
    (E : Type)
    (soul : E)
    (canCommitVenial canBeReleased : E → Prop)
    (immutability : ¬ canCommitVenial soul)
    (reciprocity : ∀ x, canBeReleased x → canCommitVenial x)
    : ¬ canBeReleased soul := fun h => immutability (reciprocity soul h)

/-- ST App. 1.6. The tree remains where it falls (objection 3). -/
theorem a_strict_identity_of_all_moral_properties_would_preserve_a_venial_fault_until_judgment
    (E : Type)
    (death judgmentDay : E)
    (retainsVenial : E → Prop)
    (atDeath : retainsVenial death)
    (immobility : ∀ p : E → Prop, p death ↔ p judgmentDay)
    : retainsVenial judgmentDay := (immobility retainsVenial).mp atDeath

/-- ST App. 1.6. Can contrition occur beyond the time for merit? (objection 4). -/
theorem absence_of_all_merit_would_exclude_contrition_that_remits_actual_fault
    (E : Type)
    (soul : E)
    (canMerit canBeContrite canReceiveRemission : E → Prop)
    (noMerit : ¬ canMerit soul)
    (contritionMerits : ∀ x, canBeContrite x → canMerit x)
    (remissionNeedsContrition : ∀ x, canReceiveRemission x → canBeContrite x)
    : ¬ canReceiveRemission soul := fun h => noMerit (contritionMerits soul (remissionNeedsContrition soul h))

/-- ST App. 1.6. Does guilt require the continuing presence of its occasion? (objection 5). -/
theorem the_objection_infers_absence_of_guilt_from_absence_of_its_originating_inclination
    (E : Type)
    (separated : E)
    (carnalInclination venialGuilt : E → Prop)
    (noFomes : ¬ carnalInclination separated)
    (continuingDependence : ∀ x, venialGuilt x → carnalInclination x)
    : ¬ venialGuilt separated := fun h => noFomes (continuingDependence separated h)

/-- ST App. 1.6. A restriction in the patristic testimony (contrary argument 1). -/
theorem a_restriction_to_light_faults_cannot_be_explained_by_a_penal_effect_also_found_for_grave_faults
    (E : Type)
    (grave : E)
    (penalDebtCleared lightFault : E → Prop)
    (canClearDebt : penalDebtCleared grave)
    (notLight : ¬ lightFault grave)
    : ¬ (∀ x, penalDebtCleared x → lightFault x) := fun h => notLight (h grave canClearDebt)

/-- ST App. 1.6. Wood, hay and stubble (contrary argument 2). -/
theorem the_application_of_pauls_combustible_materials_depends_on_an_interpretive_rule
    (E F : Type)
    (stubble : E)
    (fault : F)
    (figures : E → F → Prop)
    (consumed : E → Prop)
    (remitted : F → Prop)
    (reading : figures stubble fault)
    (image : consumed stubble)
    (significance : ∀ x y, figures x y → consumed x → remitted y)
    : remitted fault := significance stubble fault reading image

/-- ST App. 1.6. Two readings of the gloss (reply 1). -/
theorem a_gloss_restricted_to_mortal_sin_and_a_merit_earned_earlier_leave_two_distinct_answers
    (E : Type)
    (fault : E)
    (venial mortal meritBefore correctedByLaterPenalty : E → Prop)
    (light : venial fault)
    (exclusivity : ∀ x, venial x → ¬ mortal x)
    (antecedentMerit : meritBefore fault)
    (efficacy : ∀ x, meritBefore x → correctedByLaterPenalty x)
    : ¬ mortal fault ∧ correctedByLaterPenalty fault := ⟨exclusivity fault light, efficacy fault antecedentMerit⟩

/-- ST App. 1.6. Origin of a fault and principle of remission (reply 2). -/
theorem distinct_causes_support_remission_without_the_capacity_for_a_new_venial_fault
    (E : Type)
    (soul : E)
    (hasFomes gracedWill canCommitVenial canReceiveRemission : E → Prop)
    (noFomes : ¬ hasFomes soul)
    (remainingGrace : gracedWill soul)
    (occurrence : ∀ x, canCommitVenial x → hasFomes x)
    (remission : ∀ x, gracedWill x → canReceiveRemission x)
    : ¬ canCommitVenial soul ∧ canReceiveRemission soul := ⟨fun h => noFomes (occurrence soul h), remission soul remainingGrace⟩

/-- ST App. 1.6. The state measured by charity (reply 3). -/
theorem stability_of_charity_does_not_entail_immutability_of_every_venial_fault
    (E : Type)
    (before after : E)
    (charityDegree : E → Nat)
    (guiltyOfVenial : E → Prop)
    (sameState : charityDegree before = charityDegree after)
    (earlierFault : guiltyOfVenial before)
    (remitted : ¬ guiltyOfVenial after)
    : ¬ (∀ x y, charityDegree x = charityDegree y → (guiltyOfVenial x ↔ guiltyOfVenial y)) := fun h => remitted ((h before after sameState).mp earlierFault)

/-- ST App. 1.6. Essential and accidental reward (reply 4). -/
theorem the_exclusion_of_merit_for_essential_reward_leaves_room_for_an_accidental_effect
    (E : Type)
    (soul : E)
    (meritsEssential meritsAccidental gainsRemission : E → Prop)
    (fixedEnd : ¬ meritsEssential soul)
    (stillInPassage : meritsAccidental soul)
    (scope : ∀ x, meritsAccidental x → gainsRemission x)
    : ¬ meritsEssential soul ∧ gainsRemission soul := ⟨fixedEnd, scope soul stillInPassage⟩

/-- ST App. 1.6. An effect remaining in the mind (reply 5). -/
theorem cessation_of_an_originating_disposition_need_not_remove_its_acquired_effect
    (E : Type)
    (later : E)
    (bodilyInclination mentalFault : E → Prop)
    (separation : ¬ bodilyInclination later)
    (lastingEffect : mentalFault later)
    : ¬ (∀ t, ¬ bodilyInclination t → ¬ mentalFault t) := fun h => h later separation lastingEffect

end Aquinas.Supplement
