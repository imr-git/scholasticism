import Scholasticism.Aquinas.AppendixPurificationDebt

namespace Aquinas.Supplement

/-- The definition expressly invoked by the first contrary argument. -/
def meetsContritionDefinition {Act : Type} (sorrowForSin chosen purposeConfession purposeSatisfaction : Act → Prop)
    (act : Act) : Prop := sorrowForSin act ∧ chosen act ∧ purposeConfession act ∧ purposeSatisfaction act

/-- ST Suppl. 1.1. The definition invoked as authority (contrary argument 1). -/
theorem the_cited_definition_contains_voluntary_sorrow_and_both_purposes
    (E : Type)
    (act : E)
    (sorrowForSin chosen purposeConfession purposeSatisfaction : E → Prop)
    (definitionApplies : meetsContritionDefinition sorrowForSin chosen purposeConfession purposeSatisfaction act)
    : (sorrowForSin act ∧ chosen act) ∧ (purposeConfession act ∧ purposeSatisfaction act) := ⟨⟨definitionApplies.1, definitionApplies.2.1⟩, definitionApplies.2.2⟩

/-- ST Suppl. 2.1. The wish to leave mortal life (objection 1). -/
theorem the_objector_places_mortal_life_itself_under_the_object_of_penitential_sorrow
    (E : Type)
    (mortalLife : E)
    (penal : E → Prop)
    (oughtToRepentOf : E → Prop)
    (mortality : penal mortalLife)
    (augustinianReading : oughtToRepentOf mortalLife)
    : ∃ z, penal z ∧ oughtToRepentOf z := ⟨mortalLife, mortality, augustinianReading⟩

/-- ST Suppl. 2.1. Sorrow over a lost virtue (objection 2). -/
theorem loss_of_virtue_underlies_the_second_argument_for_penal_objects_of_contrition
    (E : Type)
    (lossOfVirtue : E)
    (penal shouldGrieve objectOfContrition : E → Prop)
    (privation : penal lossOfVirtue)
    (counsel : shouldGrieve lossOfVirtue)
    (identification : ∀ x, shouldGrieve x → objectOfContrition x)
    : ∃ x, penal x ∧ objectOfContrition x := ⟨lossOfVirtue, privation, identification lossOfVirtue counsel⟩

/-- ST Suppl. 2.1. Holding a penalty and repudiating a fault (contrary argument 1). -/
theorem the_penalty_held_by_the_penitent_is_excluded_under_the_opposed_attitudes_premise
    (E : Type)
    (penalty : E)
    (voluntarilyHolds grievesAsRepudiated : E → Prop)
    (wordplay : voluntarilyHolds penalty)
    (attitudes : ∀ x, grievesAsRepudiated x → ¬ voluntarilyHolds x)
    : ¬ grievesAsRepudiated penalty := fun h => attitudes penalty h wordplay

/-- ST Suppl. 2.1. What is lamented in mortal life (reply 1). -/
theorem sorrow_at_the_faults_of_mortal_life_need_not_make_mortality_itself_a_fault
    (E : Type)
    (life fault : E)
    (occasions : E → E → Prop)
    (properObject : E → Prop)
    (weakness : occasions life fault)
    (chosenFault : properObject fault)
    (mereMortality : ¬ properObject life)
    : ∃ x y, occasions x y ∧ properObject y ∧ ¬ properObject x := ⟨life, fault, weakness, chosenFault, mereMortality⟩

/-- ST Suppl. 2.1. The loss as a motive (reply 2). -/
theorem a_consequence_can_motivate_repudiating_its_cause_without_becoming_that_cause
    (E : Type)
    (loss fault : E)
    (promptsSorrowOver : E → E → Prop)
    (constitutesFault : E → Prop)
    (motive : promptsSorrowOver loss fault)
    (wrong : constitutesFault fault)
    (privationAsSuch : ¬ constitutesFault loss)
    : loss ≠ fault ∧ promptsSorrowOver loss fault := ⟨fun h => privationAsSuch (h ▸ wrong), motive⟩

/-- ST Suppl. 2.2. Moral deformity and the act as a being (objection 1). -/
theorem the_objector_extends_contrition_to_inherited_fault_through_a_shared_deformity
    (E : Type)
    (inherited actual : E)
    (disordered objectOfContrition : E → Prop)
    (inheritedDefect : disordered inherited)
    (actualDefect : disordered actual)
    (proposedCriterion : ∀ x, disordered x → objectOfContrition x)
    : objectOfContrition inherited ∧ objectOfContrition actual := ⟨proposedCriterion inherited inheritedDefect, proposedCriterion actual actualDefect⟩

/-- ST Suppl. 2.2. Displeasure at separation from God (objection 2). -/
theorem displeasure_at_alienation_would_be_contrition_if_every_such_displeasure_were_penitential
    (E : Type)
    (inheritedAlienation : E)
    (separatesFromVision meritsDispleasure properContrition : E → Prop)
    (loss : separatesFromVision inheritedAlienation)
    (displeasure : ∀ x, separatesFromVision x → meritsDispleasure x)
    (broadReading : ∀ x, meritsDispleasure x → properContrition x)
    : properContrition inheritedAlienation := broadReading inheritedAlienation (displeasure inheritedAlienation loss)

/-- ST Suppl. 2.2. A remedy proportioned to its disease (contrary argument 1). -/
theorem a_remedy_reversing_a_personal_choice_is_not_required_for_a_fault_contracted_without_that_choice
    (E : Type)
    (inherited : E)
    (contractedByOwnWill requiresReversalOfOwnChoice : E → Prop)
    (origin : ¬ contractedByOwnWill inherited)
    (proportion : ∀ x, requiresReversalOfOwnChoice x → contractedByOwnWill x)
    : ¬ requiresReversalOfOwnChoice inherited := fun h => origin (proportion inherited h)

/-- ST Suppl. 2.2. Two features of the object (reply 1). -/
theorem disorder_without_a_personal_voluntary_origin_does_not_suffice_for_contrition_in_the_strict_sense
    (E : Type)
    (inherited : E)
    (disordered voluntaryOrigin directObject : E → Prop)
    (defect : disordered inherited)
    (origin : ¬ voluntaryOrigin inherited)
    (formalObject : ∀ x, directObject x → disordered x ∧ voluntaryOrigin x)
    : disordered inherited ∧ ¬ directObject inherited := ⟨defect, fun h => origin (formalObject inherited h).2⟩

/-- ST Suppl. 2.2. Which aversion calls for contrition? (reply 2). -/
theorem alienation_and_voluntary_aversion_have_different_extensions
    (E : Type)
    (inherited : E)
    (alienation voluntaryAversion : E → Prop)
    (deprivation : alienation inherited)
    (noOwnTurning : ¬ voluntaryAversion inherited)
    : ¬ (∀ x, alienation x → voluntaryAversion x) := fun h => noOwnTurning (h inherited deprivation)

/-- ST Suppl. 2.3. Can sorrow heal an offense committed through sorrow? (objection 1). -/
theorem sorrow_could_not_heal_envious_sorrow_if_healing_required_a_different_affective_kind
    (E F : Type)
    (contrite envious : E)
    (affectiveKind : E → F)
    (heals : E → E → Prop)
    (sharedSorrow : affectiveKind contrite = affectiveKind envious)
    (opposedKinds : ∀ x y, heals x y → affectiveKind x ≠ affectiveKind y)
    : ¬ heals contrite envious := fun h => opposedKinds contrite envious h sharedSorrow

/-- ST Suppl. 2.3. A forgotten sin (objection 2). -/
theorem what_has_completely_escaped_knowledge_cannot_be_the_present_object_of_an_express_act
    (E : Type)
    (forgotten : E)
    (presentlyKnown expresslyRepentsOf : E → Prop)
    (oblivion : ¬ presentlyKnown forgotten)
    (cognition : ∀ x, expresslyRepentsOf x → presentlyKnown x)
    : ¬ expresslyRepentsOf forgotten := fun h => oblivion (cognition forgotten h)

/-- ST Suppl. 2.3. Ignorance as a proposed excuse (objection 3). -/
theorem the_objection_depends_on_ignorance_wholly_removing_voluntariness
    (E : Type)
    (deed : E)
    (doneInIgnorance voluntary callsForContrition : E → Prop)
    (ignorance : doneInIgnorance deed)
    (totalExcuse : ∀ x, doneInIgnorance x → ¬ voluntary x)
    (reparation : ∀ x, callsForContrition x → voluntary x)
    : ¬ callsForContrition deed := fun h => totalExcuse deed ignorance (reparation deed h)

/-- ST Suppl. 2.3. A venial fault still present (objection 4). -/
theorem a_remaining_venial_fault_would_be_excluded_if_every_proper_object_were_cleared_by_any_contrition
    (E : Type)
    (lesser : E)
    (persistsAfterThisAct objectOfAnyContrition : E → Prop)
    (remains : persistsAfterThisAct lesser)
    (proposedScope : ∀ x, objectOfAnyContrition x → ¬ persistsAfterThisAct x)
    : ¬ objectOfAnyContrition lesser := fun h => proposedScope lesser h remains

/-- ST Suppl. 2.3. Penance and its first part (contrary argument 1). -/
theorem the_first_part_of_an_applicable_penitential_remedy_extends_to_each_actual_fault
    (E : Type)
    (actualFault penanceApplies contritionApplies : E → Prop)
    (medicine : ∀ x, actualFault x → penanceApplies x)
    (firstPart : ∀ x, penanceApplies x → contritionApplies x)
    : ∀ x, actualFault x → contritionApplies x := fun x hx => firstPart x (medicine x hx)

/-- ST Suppl. 2.3. Justification as the intervening term (contrary argument 2). -/
theorem remission_via_justification_requires_contrition
    (E : Type)
    (remitted justifiedByGrace requiresContrition : E → Prop)
    (pardon : ∀ x, remitted x → justifiedByGrace x)
    (movement : ∀ x, justifiedByGrace x → requiresContrition x)
    : ∀ x, remitted x → requiresContrition x := fun x hx => movement x (pardon x hx)

/-- ST Suppl. 2.3. The formal opposition of the two choices (reply 1). -/
theorem contrary_elections_can_both_be_realized_in_acts_of_sorrow
    (E F : Type)
    (envy contrition : E)
    (kind : E → F)
    (approvesEnviousObject : E → Prop)
    (affect : kind envy = kind contrition)
    (wrongChoice : approvesEnviousObject envy)
    (repudiation : ¬ approvesEnviousObject contrition)
    : kind envy = kind contrition ∧ envy ≠ contrition := ⟨affect, fun h => repudiation (h ▸ wrongChoice)⟩

/-- ST Suppl. 2.3. Partial memory, complete oblivion and recollection (reply 2). -/
theorem later_recollection_can_restore_the_requirement_of_specific_contrition
    (E : Type)
    (forgotten recalled : E)
    (specificallyKnown specificDuty generalContritionSuffices : E → Prop)
    (before : ¬ specificallyKnown forgotten)
    (after : specificallyKnown recalled)
    (excuse : ∀ t, ¬ specificallyKnown t → generalContritionSuffices t)
    (renewedDuty : ∀ t, specificallyKnown t → specificDuty t)
    : generalContritionSuffices forgotten ∧ specificDuty recalled := ⟨excuse forgotten before, renewedDuty recalled after⟩

/-- ST Suppl. 2.3. Complete and partial excuse (reply 3). -/
theorem ignorance_can_be_present_together_with_a_remaining_voluntary_fault
    (E : Type)
    (caseOfIgnorance : E)
    (ignorant voluntarilyDisordered callsForContrition : E → Prop)
    (limitedKnowledge : ignorant caseOfIgnorance)
    (residualFault : voluntarilyDisordered caseOfIgnorance)
    (remedy : ∀ x, voluntarilyDisordered x → callsForContrition x)
    : ¬ (∀ x, ignorant x → ¬ callsForContrition x) := fun h => h caseOfIgnorance limitedKnowledge (remedy caseOfIgnorance residualFault)

/-- ST Suppl. 2.3. Different objects of particular contrition (reply 4). -/
theorem the_target_of_a_particular_act_of_contrition_limits_the_inference_from_what_remains
    (E : Type)
    (mortalAct venialAct : E)
    (remainingLesserFault : E → Prop)
    (firstScope : remainingLesserFault mortalAct)
    (directRemedy : ¬ remainingLesserFault venialAct)
    : mortalAct ≠ venialAct := fun h => directRemedy (h ▸ firstScope)

end Aquinas.Supplement
