import Scholasticism.Aquinas.OneIntellectualFacultyAndDifferentModesOfKnowing

namespace Aquinas.TheFirstMovementAndTheCondemnationNamedInRomans

/-- I-II.89.5, arg. 1. The objection passes from a promise to those in Christ to condemnation outside that class, then assigns the condemnation to the particular impulse. -/
theorem pauls_release_from_condemnation_for_those_in_christ_reaches_each_first_movement_of_another_person_only_with_a_converse_and_an_attribution_rule
    {P : Type}
    (person : P)
    (inChrist spared movementMortallyImputed : P → Prop)
    (outside : ¬ inChrist person)
    (converse : ∀ p, spared p → inChrist p)
    (attribution : ∀ p, ¬ spared p → movementMortallyImputed p) :
    ¬ spared person ∧ movementMortallyImputed person := by
  have n := fun h => outside (converse _ h)
  exact ⟨n,attribution _ n⟩

/-- I-II.89.5, ad 1. Aquinas interprets Romans 8:1 here as removal of original liability while the tinder remains. Its persistence does not show a newly chosen mortal fault. -/
theorem the_same_remaining_impulse_in_two_persons_can_have_different_significance_for_an_inherited_debt_without_establishing_new_mortal_consent
    {P : Type}
    (renewed unrenewed : P)
    (feels debt newConsent : P → Prop)
    (common : feels renewed ∧ feels unrenewed)
    (remission : ¬ debt renewed)
    (remains : debt unrenewed)
    (spontaneous : ¬ newConsent unrenewed) :
    (feels renewed ∧ ¬ debt renewed) ∧ (feels unrenewed ∧ debt unrenewed ∧ ¬ newConsent unrenewed) ∧ ¬ (∀ p, feels p → debt p) := ⟨⟨common.1,remission⟩,⟨common.2,remains,spontaneous⟩,fun h => remission (h _ common.1)⟩

/-- I-II.89.5, arg. 2. Anselm distinguishes feeling and consenting even while speaking of condemnation. The objection supplies the further attribution to the act. -/
theorem anselms_assertion_of_condemnation_without_consent_requires_an_additional_identification_to_convict_the_particular_movement_as_a_new_mortal_fault
    {P : Type}
    (person : P)
    (feels consents liable newlyMortal : P → Prop)
    (caseOf : feels person ∧ ¬ consents person)
    (anselm : liable person)
    (bridge : ∀ p, feels p → liable p → newlyMortal p) :
    (liable person ∧ ¬ consents person) ∧ newlyMortal person := ⟨⟨anselm,caseOf.2⟩,bridge _ caseOf.1 anselm⟩

/-- I-II.89.5, arg. 3. Anselm says the human being was made so that he ought not feel such disordered motion. The objection reads this as a rule for each personal choice. -/
theorem an_original_requirement_to_be_free_of_disordered_movement_implies_a_new_actual_fault_only_if_its_violation_is_an_actual_choice
    {P : Type}
    (person : P)
    (fallsShort newlyCulpable : P → Prop)
    (originalDebt : fallsShort person)
    (personalImputation : ∀ p, fallsShort p → newlyCulpable p) :
    newlyCulpable person := personalImputation _ originalDebt

/-- I-II.89.5, ad 3. Aquinas assigns the requirement to original justice. Actual fault would require the consent missing from the case under discussion. -/
theorem a_defect_relative_to_original_justice_can_be_present_without_a_newly_imputable_choice
    {P : Type}
    (person : P)
    (lacksOriginal consent actualFault : P → Prop)
    (condition : lacksOriginal person)
    (involuntary : ¬ consent person)
    (account : ∀ p, actualFault p → consent p) :
    (lacksOriginal person ∧ ¬ actualFault person) ∧ ¬ (∀ p, lacksOriginal p → actualFault p) := by
  have n := fun h => involuntary (account _ h)
  exact ⟨⟨condition,n⟩,fun h => n (h _ condition)⟩

/-- I-II.89.5, s. c.. Peter’s speech about Cornelius supplies the premise about partiality. The comparison holds the morally relevant features of the two first movements fixed. -/
theorem the_impartiality_appealed_to_in_acts_applies_to_the_same_kind_of_unconsented_movement_in_both_cases
    {P : Type}
    (first second : P)
    (sameCase : P → P → Prop)
    (charged : P → Prop)
    (parallel : sameCase first second)
    (impartial : ∀ p q, sameCase p q → (charged p ↔ charged q))
    (firstCase : ¬ charged first) :
    ¬ charged second := fun h => firstCase ((impartial _ _ parallel).mpr h)

/-- I-II.89.5, co.. The sensory power is alike in the two agents. A first motion belonging only to it lacks the rational consent constitutive of this imputation. -/
theorem the_lack_of_consent_excludes_mortal_imputation_to_a_first_sensory_movement_in_both_a_believer_and_an_unbeliever
    {P : Type}
    (believer unbeliever : P)
    (unbelieving assents mortal : P → Prop)
    (status : unbelieving unbeliever ∧ ¬ unbelieving believer)
    (movement : ¬ assents unbeliever ∧ ¬ assents believer)
    (agency : ∀ p, mortal p → assents p) :
    (unbelieving unbeliever ∧ ¬ mortal unbeliever) ∧ (¬ unbelieving believer ∧ ¬ mortal believer) ∧ ¬ (∀ p, unbelieving p → mortal p) := by
  have u := Aquinas.MoralVenialEffects.absence_of_faith_does_not_supply_missing_deliberate_consent unbelieving assents mortal unbeliever status.1 movement.1 agency
  exact ⟨u,⟨status.2,fun h => movement.2 (agency _ h)⟩,fun h => u.2 (h _ u.1)⟩

end Aquinas.TheFirstMovementAndTheCondemnationNamedInRomans
