import Scholasticism.Aquinas.SupplementMinistersOfAnointing

namespace Aquinas.Supplement

/-- ST Suppl. 32.1. A healthy person in spiritual need (objection 1). -/
theorem spiritual_need_would_extend_anointing_to_a_physically_healthy_person_if_it_were_a_sufficient_condition
    (E : Type)
    (healthy : E)
    (bodilyWell needsSpiritualHealing eligible : E → Prop)
    (caseOfNeed : bodilyWell healthy ∧ needsSpiritualHealing healthy)
    (eligibilityRule : ∀ x, needsSpiritualHealing x → eligible x)
    : ∃ x, bodilyWell x ∧ eligible x := ⟨healthy, caseOfNeed.1, eligibilityRule healthy caseOfNeed.2⟩

/-- ST Suppl. 32.1. Entry and departure considered without qualification (objection 2). -/
theorem a_physically_healthy_person_facing_death_tests_an_unrestricted_analogy_between_entry_and_departure
    (E : Type)
    (prisoner : E)
    (nearDeparture physicallyIll eligible : E → Prop)
    (exampleCase : nearDeparture prisoner ∧ ¬ physicallyIll prisoner)
    (allDeparting : ∀ x, nearDeparture x → eligible x)
    : ∃ x, eligible x ∧ ¬ physicallyIll x := ⟨prisoner, allDeparting prisoner exampleCase.1, exampleCase.2⟩

/-- ST Suppl. 32.1. The sick person in James (contrary argument 1). -/
theorem restricting_the_scope_of_jamess_instruction_to_its_stated_subject_restricts_the_rite_to_the_sick
    (E : Type)
    (person : E)
    (eligible addressed sick : E → Prop)
    (scope : ∀ x, eligible x → addressed x)
    (james : ∀ x, addressed x → sick x)
    (candidate : eligible person)
    : sick person := james person (scope person candidate)

/-- ST Suppl. 32.1. Treatment and outcome (reply 1). -/
theorem fitness_for_a_sign_of_bodily_treatment_does_not_require_actual_bodily_recovery
    (E : Type)
    (patient : E)
    (fittingForTreatment receivedSign recovered : E → Prop)
    (recipient : receivedSign patient)
    (fitness : ∀ x, receivedSign x → fittingForTreatment x)
    (noRecovery : ¬ recovered patient)
    : fittingForTreatment patient ∧ ¬ recovered patient := ⟨fitness patient recipient, noRecovery⟩

/-- ST Suppl. 32.1. The qualification on both sides (reply 2). -/
theorem the_entry_and_departure_analogy_preserves_recipients_capacity_for_the_outward_sign
    (E : Type)
    (entrant departing : E)
    (admittedToBaptism canBeWashed admittedToAnointing fitForTreatment : E → Prop)
    (entry : admittedToBaptism entrant)
    (entryRule : ∀ x, admittedToBaptism x → canBeWashed x)
    (endRule : ∀ x, admittedToAnointing x → fitForTreatment x)
    (noTreatment : ¬ fitForTreatment departing)
    : canBeWashed entrant ∧ ¬ admittedToAnointing departing := ⟨entryRule entrant entry, fun h => noTreatment (endRule departing h)⟩

/-- ST Suppl. 32.2. What James leaves unspecified (objection 1). -/
theorem an_unspecified_kind_of_sickness_gives_universal_administration_only_if_the_stage_is_also_unrestricted
    (E : Type)
    (patient : E)
    (sick namedInInstruction eligible : E → Prop)
    (illness : sick patient)
    (unrestrictedKind : ∀ x, sick x → namedInInstruction x)
    (unrestrictedStage : ∀ x, namedInInstruction x → eligible x)
    : eligible patient := unrestrictedStage patient (unrestrictedKind patient illness)

/-- ST Suppl. 32.2. The range of a remedy (objection 2). -/
theorem the_greater_dignity_of_a_remedy_extends_its_range_only_under_a_monotonicity_assumption
    (E F : Type)
    (physical sacramental : E)
    (patient : F)
    (higher : E → E → Prop)
    (indicated : E → F → Prop)
    (ranking : higher sacramental physical)
    (ordinaryMedicine : indicated physical patient)
    (rangeRule : ∀ r s x, higher r s → indicated s x → indicated r x)
    : indicated sacramental patient := rangeRule sacramental physical patient ranking ordinaryMedicine

/-- ST Suppl. 32.2. The designation final (contrary argument 1). -/
theorem a_sickness_without_danger_of_departure_blocks_the_inference_from_illness_alone
    (E : Type)
    (person : E)
    (sick inDanger eligible : E → Prop)
    (caseAtHand : sick person ∧ ¬ inDanger person)
    (finalRite : ∀ x, eligible x → inDanger x)
    : ¬ (∀ x, sick x → eligible x) := fun h => caseAtHand.2 (finalRite person (h person caseAtHand.1))

/-- ST Suppl. 32.2. Kind of illness and present condition (reply 1). -/
theorem eligibility_at_some_stage_of_a_kind_does_not_give_eligibility_at_every_stage_of_that_kind
    (E F : Type)
    (kind : E)
    (mild severe : F)
    (instanceOf : F → E → Prop)
    (eligible : F → Prop)
    (sameKind : instanceOf mild kind ∧ instanceOf severe kind)
    (differentStages : ¬ eligible mild ∧ eligible severe)
    : (∃ x, instanceOf x kind ∧ eligible x) ∧ ¬ (∀ x, instanceOf x kind → eligible x) := ⟨⟨severe, sameKind.2, differentStages.2⟩, fun h => differentStages.1 (h mild sameKind.1)⟩

/-- ST Suppl. 32.2. Two principal ends (reply 2). -/
theorem different_principal_ends_allow_a_single_sick_person_to_be_eligible_for_ordinary_treatment_alone
    (E : Type)
    (patient : E)
    (sick departing bodilyCare finalAnointing : E → Prop)
    (condition : sick patient ∧ ¬ departing patient)
    (medicine : ∀ x, sick x → bodilyCare x)
    (spiritualEnd : ∀ x, finalAnointing x → departing x)
    : bodilyCare patient ∧ ¬ finalAnointing patient := ⟨medicine patient condition.1, fun h => condition.2 (spiritualEnd patient h)⟩

/-- ST Suppl. 32.3. From danger to this remedy (objection 1). -/
theorem danger_from_an_illness_entails_eligibility_only_if_danger_suffices_for_this_particular_remedy
    (E : Type)
    (recipient : E)
    (endangered requiresAid eligibleForAnointing : E → Prop)
    (danger : endangered recipient)
    (aid : ∀ x, endangered x → requiresAid x)
    (specificity : ∀ x, requiresAid x → eligibleForAnointing x)
    : eligibleForAnointing recipient := specificity recipient (aid recipient danger)

/-- ST Suppl. 32.3. The parallel with baptism (objection 2). -/
theorem permission_for_baptism_is_insufficient_to_transfer_anointing_without_a_shared_condition_of_reception
    (E : Type)
    (person : E)
    (mayReceiveBaptism mayReceiveAnointing : E → Prop)
    (baptismalCase : mayReceiveBaptism person)
    (dignityTransfer : ∀ x, mayReceiveBaptism x → mayReceiveAnointing x)
    : mayReceiveAnointing person := dignityTransfer person baptismalCase

/-- ST Suppl. 32.3. Recognition at the time of reception (contrary argument 1). -/
theorem a_failure_of_recognition_at_a_given_time_defeats_a_permission_that_requires_recognition
    (E F : Type)
    (person : E)
    (time : F)
    (recognizes mayReceive : E → F → Prop)
    (presentLimit : ¬ recognizes person time)
    (requisite : ∀ x t, mayReceive x t → recognizes x t)
    : ¬ mayReceive person time := fun h => presentLimit (requisite person time h)

/-- ST Suppl. 32.3. Danger and the present means of application (reply 1). -/
theorem danger_can_persist_at_a_time_when_the_required_devout_reception_is_unavailable
    (E F : Type)
    (person : E)
    (t : F)
    (inDanger canReceiveDevoutly applicable : E → F → Prop)
    (danger : inDanger person t)
    (currentIncapacity : ¬ canReceiveDevoutly person t)
    (application : ∀ x y, applicable x y → canReceiveDevoutly x y)
    : inDanger person t ∧ ¬ applicable person t := ⟨danger, fun h => currentIncapacity (application person t h)⟩

/-- ST Suppl. 32.3. Two differences in the comparison (reply 2). -/
theorem the_baptismal_exception_does_not_eliminate_the_free_act_required_by_anointing
    (E : Type)
    (person : E)
    (freeAct receivesBaptism canReceiveAnointing : E → Prop)
    (baptismalCase : receivesBaptism person ∧ ¬ freeAct person)
    (oilRequirement : ∀ x, canReceiveAnointing x → freeAct x)
    : receivesBaptism person ∧ ¬ canReceiveAnointing person := ⟨baptismalCase.1, fun h => baptismalCase.2 (oilRequirement person h)⟩

/-- ST Suppl. 32.4. Children and adults with the same illness (objection 1). -/
theorem sharing_a_physical_illness_transfers_eligibility_only_if_that_illness_fully_determines_the_remedy
    (E F : Type)
    (child adult : E)
    (illness : F)
    (hasIllness : E → F → Prop)
    (eligible : E → Prop)
    (sameDisease : hasIllness child illness ∧ hasIllness adult illness)
    (adultCase : eligible adult)
    (transfer : ∀ x y d, hasIllness x d → hasIllness y d → eligible y → eligible x)
    : eligible child := transfer child adult illness sameDisease.1 sameDisease.2 adultCase

/-- ST Suppl. 32.4. The remnants of original sin (objection 2). -/
theorem residual_effects_of_original_sin_give_eligibility_only_if_they_suffice_without_further_personal_conditions
    (E : Type)
    (child : E)
    (hasOriginalRemnants eligible : E → Prop)
    (remnants : hasOriginalRemnants child)
    (proposedScope : ∀ x, hasOriginalRemnants x → eligible x)
    : eligible child := proposedScope child remnants

/-- ST Suppl. 32.4. What the form asks to have forgiven (contrary argument 1). -/
theorem the_fit_between_a_prayer_for_personal_fault_and_the_recipient_limits_administration_in_the_historical_argument
    (E : Type)
    (child : E)
    (personalSenseFault fittingForm eligible : E → Prop)
    (absence : ¬ personalSenseFault child)
    (form : ∀ x, fittingForm x → personalSenseFault x)
    (rule : ∀ x, eligible x → fittingForm x)
    : ¬ eligible child := fun h => absence (form child (rule child h))

/-- ST Suppl. 32.4. The relevant respect of sameness (reply 1). -/
theorem a_shared_disease_description_does_not_establish_the_same_relation_to_the_personal_fault_targeted_here
    (E F : Type)
    (child adult : E)
    (illness : F)
    (hasIllness : E → F → Prop)
    (residualPersonalFault : E → Prop)
    (shared : hasIllness child illness ∧ hasIllness adult illness)
    (distinction : ¬ residualPersonalFault child ∧ residualPersonalFault adult)
    : ¬ (∀ x y d, hasIllness x d → hasIllness y d → (residualPersonalFault x ↔ residualPersonalFault y)) := fun h => distinction.1 ((h child adult illness shared.1 shared.2).mpr distinction.2)

/-- ST Suppl. 32.4. Remnants strengthened by personal acts (reply 2). -/
theorem original_remnants_and_their_reinforcement_by_actual_sins_are_distinct_conditions
    (E : Type)
    (child : E)
    (originalRemnants reinforcedByActual specificallyTargeted : E → Prop)
    (condition : originalRemnants child ∧ ¬ reinforcedByActual child)
    (refinement : ∀ x, specificallyTargeted x → reinforcedByActual x)
    : originalRemnants child ∧ ¬ specificallyTargeted child := ⟨condition.1, fun h => condition.2 (refinement child h)⟩

end Aquinas.Supplement
