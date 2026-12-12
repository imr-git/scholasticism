import Scholasticism.Aquinas.SupplementConfessionEffects

namespace Aquinas.Supplement

/-- ST Suppl. 10.5. The duty on later recollection (objection 1). -/
theorem a_later_obligation_to_disclose_would_preclude_previous_pardon_only_if_pardon_exhausted_the_purpose_of_disclosure
    (E : Type)
    (recalled : E)
    (previouslyForgiven stillNeedsDisclosure : E → Prop)
    (obligation : stillNeedsDisclosure recalled)
    (assumedSufficiency : ∀ x, previouslyForgiven x → ¬ stillNeedsDisclosure x)
    : ¬ previouslyForgiven recalled := fun h => assumedSufficiency recalled h obligation

/-- ST Suppl. 10.5. Paul’s disclaimer of certainty (objection 2). -/
theorem certainty_of_a_clear_conscience_would_yield_certainty_of_pardon_only_under_a_further_epistemic_rule
    (E : Type)
    (penitent : E)
    (knowsNoSpecificFault knowsJustified : E → Prop)
    (ignorance : knowsNoSpecificFault penitent)
    (assumedAssurance : ∀ x, knowsNoSpecificFault x → knowsJustified x)
    (paulineLimit : ¬ knowsJustified penitent)
    : False := paulineLimit (assumedAssurance penitent ignorance)

/-- ST Suppl. 10.5. Profit from negligence (objection 3). -/
theorem the_objection_from_negligence_requires_forgiveness_under_a_general_disclosure_to_be_a_benefit_of_forgetting
    (E : Type)
    (omitted : E)
    (neglected profitsFromNegligence generallyRemitted : E → Prop)
    (lapse : neglected omitted)
    (equity : ∀ x, neglected x → ¬ profitsFromNegligence x)
    (proposedBenefit : ∀ x, generallyRemitted x → profitsFromNegligence x)
    : ¬ generallyRemitted omitted := fun h => equity omitted lapse (proposedBenefit omitted h)

/-- ST Suppl. 10.5. Two sorts of unawareness (objection 4). -/
theorem an_analogy_between_forgotten_facts_and_ignorance_of_law_requires_the_same_effect_on_sincerity
    (E : Type)
    (forgotten unrecognizedWrong : E)
    (generalConfessionEffective : E → Prop)
    (ignorantOfRule : ¬ generalConfessionEffective unrecognizedWrong)
    (transfer : generalConfessionEffective forgotten → generalConfessionEffective unrecognizedWrong)
    : ¬ generalConfessionEffective forgotten := fun h => ignorantOfRule (transfer h)

/-- ST Suppl. 10.5. Approaching as far as one can (contrary argument 1). -/
theorem a_person_disclosing_all_that_is_known_meets_a_requirement_limited_to_present_capacity
    (E F : Type)
    (person : E)
    (fault : F)
    (knows avows : E → F → Prop)
    (noPossibleDisclosureOmitted : E → Prop)
    (allKnown : ∀ x, knows person x → avows person x)
    (capacity : ∀ y, (∀ x, knows y x → avows y x) → noPossibleDisclosureOmitted y)
    (forgotten : ¬ knows person fault)
    : noPossibleDisclosureOmitted person ∧ ¬ knows person fault := ⟨capacity person allKnown, forgotten⟩

/-- ST Suppl. 10.5. Innocent forgetting and the indivisibility of pardon (contrary argument 2). -/
theorem nondeceptive_ignorance_of_a_fact_does_not_supply_the_obstacle_of_fiction
    (E : Type)
    (penitent : E)
    (forgottenFact sincereAsToDisclosure receivesPardon : E → Prop)
    (forgetfulness : forgottenFact penitent)
    (excuse : ∀ x, forgottenFact x → sincereAsToDisclosure x)
    (fruit : ∀ x, sincereAsToDisclosure x → receivesPardon x)
    : receivesPardon penitent := fruit penitent (excuse penitent forgetfulness)

/-- ST Suppl. 10.5. A sacramental judgment still to be supplied (reply 1). -/
theorem a_fault_already_absolved_can_still_require_particular_assessment_for_satisfaction
    (E : Type)
    (recalled : E)
    (absolved individuallyAssessed mustSupplyMissingAccount : E → Prop)
    (pardon : absolved recalled)
    (assessmentMissing : ¬ individuallyAssessed recalled)
    (requirement : ∀ x, absolved x → ¬ individuallyAssessed x → mustSupplyMissingAccount x)
    : absolved recalled ∧ mustSupplyMissingAccount recalled := ⟨pardon, requirement recalled pardon assessmentMissing⟩

/-- ST Suppl. 10.5. Certainty and conjecture (reply 2). -/
theorem lack_of_certain_knowledge_of_contrition_blocks_a_proposed_certainty_of_remission
    (E : Type)
    (person : E)
    (knowsTrueContrition knowsPardonWithCertainty canConjecture : E → Prop)
    (uncertainty : ¬ knowsTrueContrition person)
    (dependence : ∀ x, knowsPardonWithCertainty x → knowsTrueContrition x)
    (signs : canConjecture person)
    : ¬ knowsPardonWithCertainty person ∧ canConjecture person := ⟨fun h => uncertainty (dependence person h), signs⟩

/-- ST Suppl. 10.5. What the omission leaves outstanding (reply 3). -/
theorem a_diminished_effect_and_a_renewed_obligation_block_the_supposed_gain_from_forgetting
    (actualBenefit fullerBenefit : Nat)
    (laterDisclosureOwed : Prop)
    (reduced : actualBenefit < fullerBenefit)
    (onRecollection : laterDisclosureOwed)
    : actualBenefit ≠ fullerBenefit ∧ laterDisclosureOwed := ⟨Nat.ne_of_lt reduced, onRecollection⟩

/-- ST Suppl. 10.5. Fact, law and the obstacle to fruit (reply 4). -/
theorem ignorance_of_a_particular_fact_can_excuse_concealment_without_excusing_a_culpable_ignorance_of_law
    (E : Type)
    (forgottenCase culpableLegalIgnorance : E)
    (excusesAppearanceOfFiction : E → Prop)
    (fact : excusesAppearanceOfFiction forgottenCase)
    (law : ¬ excusesAppearanceOfFiction culpableLegalIgnorance)
    : forgottenCase ≠ culpableLegalIgnorance := fun h => law (h ▸ fact)

end Aquinas.Supplement
