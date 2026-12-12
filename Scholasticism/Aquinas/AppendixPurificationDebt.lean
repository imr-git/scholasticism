import Scholasticism.Aquinas.AppendixPurificationRemission

namespace Aquinas.Supplement

/-- ST App. 1.7. Does purification presuppose defilement? (objection 1). -/
theorem identifying_every_object_of_purification_with_intrinsic_defilement_would_exclude_penal_debt
    (E : Type)
    (debt : E)
    (intrinsicallyDefiled mayBePurged : E → Prop)
    (penalNature : ¬ intrinsicallyDefiled debt)
    (restriction : ∀ x, mayBePurged x → intrinsicallyDefiled x)
    : ¬ mayBePurged debt := fun h => penalNature (restriction debt h)

/-- ST App. 1.7. Penalty opposed to penalty (objection 2). -/
theorem the_principle_that_only_contraries_purge_does_not_treat_two_penalties_as_contraries
    (E : Type)
    (firstPenalty secondPenalty : E)
    (opposed canPurge : E → E → Prop)
    (sameKind : ¬ opposed firstPenalty secondPenalty)
    (removal : ∀ x y, canPurge x y → opposed x y)
    : ¬ canPurge firstPenalty secondPenalty := fun h => sameKind (removal firstPenalty secondPenalty h)

/-- ST App. 1.7. The furnace of tribulation (objection 3). -/
theorem the_earthly_tribulation_reading_needs_an_exclusivity_premise_to_rule_out_posthumous_purification
    (E : Type)
    (fireText : E)
    (signifiesEarthly signifiesLater : E → Prop)
    (gloss : signifiesEarthly fireText)
    (exclusivity : ∀ x, signifiesEarthly x → ¬ signifiesLater x)
    : ¬ signifiesLater fireText := exclusivity fireText gloss

/-- ST App. 1.7. An argument from the lesser to the greater (contrary argument 1). -/
theorem the_stronger_purifying_penalty_can_discharge_a_debt_if_satisfaction_is_monotonic_in_its_measure
    (E : Type)
    (earthly later : E)
    (severity : E → Nat)
    (canDischarge : E → Prop)
    (satisfaction : canDischarge earthly)
    (stronger : severity earthly ≤ severity later)
    (greaterForce : ∀ x y, canDischarge x → severity x ≤ severity y → canDischarge y)
    : canDischarge later := greaterForce earthly later satisfaction stronger

/-- ST App. 1.7. Defilement by relation to its cause (reply 1). -/
theorem liability_can_derive_from_a_defiled_cause_without_itself_being_intrinsically_defiled
    (E : Type)
    (debt fault : E)
    (intrinsicallyDefiled : E → Prop)
    (causedBy : E → E → Prop)
    (liability : causedBy debt fault)
    (moralDisorder : intrinsicallyDefiled fault)
    (distinction : ¬ intrinsicallyDefiled debt)
    : (∃ x, causedBy debt x ∧ intrinsicallyDefiled x) ∧ ¬ intrinsicallyDefiled debt := ⟨⟨fault, liability, moralDisorder⟩, distinction⟩

/-- ST App. 1.7. Penalty and the obligation to endure it (reply 2). -/
theorem fulfillment_excludes_the_outstanding_obligation_to_endure_the_same_due_penalty
    (E : Type)
    (sentence : E)
    (enduredStillDue outstanding : E → Prop)
    (paid : enduredStillDue sentence)
    (unpaidCondition : ∀ x, outstanding x → ¬ enduredStillDue x)
    : ¬ outstanding sentence := fun h => unpaidCondition sentence h paid

/-- ST App. 1.7. Plurality of scriptural senses (reply 3). -/
theorem the_same_scriptural_image_can_have_two_referents
    (E F : Type)
    (paulineFire : E)
    (presentTrial futurePenalty : F)
    (signifies : E → F → Prop)
    (gloss : signifies paulineFire presentTrial)
    (anotherSense : signifies paulineFire futurePenalty)
    (distinction : presentTrial ≠ futurePenalty)
    : ¬ (∀ x y, signifies paulineFire x → signifies paulineFire y → x = y) := fun h => distinction (h presentTrial futurePenalty gloss anotherSense)

/-- ST App. 1.8. Proportion between severity and debt (objection 1). -/
theorem the_same_duration_follows_if_two_debts_scale_by_the_same_factor_as_two_rates
    (lowRate highRate days : Nat)
    (larger : lowRate < highRate)
    : (lowRate * days) + ((highRate - lowRate) * days) = highRate * days := by
  rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt larger)]

/-- ST App. 1.8. An analogy with heaven and hell (objection 2). -/
theorem the_parallel_with_the_two_final_states_requires_purgation_to_be_fixed_in_the_same_way
    (E : Type)
    (purification : E)
    (immovablyRooted equalDurationForAll : E → Prop)
    (analogyHypothesis : immovablyRooted purification)
    (finalStatesRule : ∀ x, immovablyRooted x → equalDurationForAll x)
    : equalDurationForAll purification := finalStatesRule purification analogyHypothesis

/-- ST App. 1.8. Different times of burning (contrary argument 1). -/
theorem pauls_different_combustibles_can_signify_unequal_times_of_purification
    (E F : Type)
    (wood straw : E)
    (firstFault secondFault : F)
    (burnsFor : E → Nat)
    (purgedFor : F → Nat)
    (physicalImage : burnsFor straw < burnsFor wood)
    (interpretationWood : purgedFor firstFault = burnsFor wood)
    (interpretationStraw : purgedFor secondFault = burnsFor straw)
    : purgedFor secondFault < purgedFor firstFault := by simpa [interpretationWood, interpretationStraw] using physicalImage

/-- ST App. 1.8. Severity and depth of attachment (reply 1). -/
theorem inversely_ranked_severity_and_duration_block_a_single_ordering_of_the_two
    (E : Type)
    (first second : E)
    (severity duration : E → Nat)
    (lessSevere : severity first < severity second)
    (longer : duration second < duration first)
    : ¬ (∀ x y, severity x < severity y → duration x ≤ duration y) := fun h => Nat.not_le_of_gt longer (h first second lessSevere)

/-- ST App. 1.8. The immobility of a final state (reply 2). -/
theorem a_venial_attachment_is_distinguished_from_the_immutable_conditions_of_the_final_states
    (E : Type)
    (charity mortalFault venialAttachment : E)
    (rootedImmovably : E → Prop)
    (saved : rootedImmovably charity)
    (lost : rootedImmovably mortalFault)
    (curable : ¬ rootedImmovably venialAttachment)
    : venialAttachment ≠ charity ∧ venialAttachment ≠ mortalFault := ⟨fun h => curable (h ▸ saved), fun h => curable (h ▸ lost)⟩

end Aquinas.Supplement
