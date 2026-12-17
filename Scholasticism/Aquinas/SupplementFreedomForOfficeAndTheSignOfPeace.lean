import Scholasticism.Aquinas.SupplementDisputedConditionsForOrders

namespace Aquinas.Supplement

/-- ST Suppl. 39.3. Possessing a power and being free to use it (objection 1). -/
theorem compatibility_of_bodily_subjection_with_a_spiritual_power_does_not_ensure_freedom_to_exercise_it
    (E : Type)
    (candidate : E)
    (underBodilyObligation spiritualCapacity freeForDuties : E → Prop)
    (compatible : underBodilyObligation candidate ∧ spiritualCapacity candidate)
    (concreteRestriction : ¬ freeForDuties candidate)
    : ¬ (∀ x, spiritualCapacity x → freeForDuties x) := fun h => concreteRestriction (h candidate compatible.2)

/-- ST Suppl. 39.3. The appeal to First Corinthians (objection 2). -/
theorem an_occasion_for_humility_would_require_promotion_only_if_no_source_of_humility_could_impede_exercise
    (E : Type)
    (condition : E)
    (canOccasionHumility barsPromotion : E → Prop)
    (paulineReading : canOccasionHumility condition)
    (generalization : ∀ x, canOccasionHumility x → ¬ barsPromotion x)
    : ¬ barsPromotion condition := generalization condition paulineReading

/-- ST Suppl. 39.3. Paulinus of Nola (objection 3). -/
theorem an_extraordinary_act_of_charity_does_not_generalize_without_a_rule_transferring_the_example
    (E : Type)
    (paulinus ordinaryCandidate : E)
    (approvedInCase permittedPromotion : E → Prop)
    (dialogues : approvedInCase paulinus)
    (inference : ∀ x y, approvedInCase x → permittedPromotion y)
    : permittedPromotion ordinaryCandidate := inference paulinus ordinaryCandidate dialogues

/-- ST Suppl. 39.3. A comparison of two kinds of subjection (contrary argument 1). -/
theorem the_argument_from_greater_subjection_requires_the_same_standard_of_sacramental_signification
    (E : Type)
    (first second : E)
    (moreSubjection : E → E → Prop)
    (excludedBySign : E → Prop)
    (historicalPremise : excludedBySign first)
    (comparison : moreSubjection second first)
    (degreeRule : ∀ x y, moreSubjection x y → excludedBySign y → excludedBySign x)
    : excludedBySign second := degreeRule second first comparison historicalPremise

/-- ST Suppl. 39.3. Simultaneous claims on service (contrary argument 2). -/
theorem an_existing_claim_on_bodily_service_may_prevent_full_exercise_without_deciding_sacramental_reception
    (E : Type)
    (candidate : E)
    (obligatedElsewhere canMeetBoth ableToExercise : E → Prop)
    (priorClaim : obligatedElsewhere candidate ∧ ¬ canMeetBoth candidate)
    (releaseNeeded : ∀ x, obligatedElsewhere x → ableToExercise x → canMeetBoth x)
    : ¬ ableToExercise candidate := fun h => priorClaim.2 (releaseNeeded candidate priorClaim.1 h)

/-- ST Suppl. 39.3. The outward acts of spiritual service (reply 1). -/
theorem a_spiritual_office_can_include_outward_duties_whose_performance_is_materially_impeded
    (E : Type)
    (candidate : E)
    (freeForTasks canExerciseOrder hasSpiritualPower : E → Prop)
    (power : hasSpiritualPower candidate)
    (restriction : ¬ freeForTasks candidate)
    (duties : ∀ x, canExerciseOrder x → freeForTasks x)
    : hasSpiritualPower candidate ∧ ¬ canExerciseOrder candidate := ⟨power, fun h => restriction (duties candidate h)⟩

/-- ST Suppl. 39.3. Two routes to humility (reply 2). -/
theorem there_can_be_an_occasion_of_humility_unaccompanied_by_the_impediment_to_exercise
    (E : Type)
    (conditionOne conditionTwo : E)
    (occasionsHumility impedesOffice : E → Prop)
    (first : occasionsHumility conditionOne ∧ impedesOffice conditionOne)
    (other : occasionsHumility conditionTwo ∧ ¬ impedesOffice conditionTwo)
    : (∃ x, occasionsHumility x ∧ impedesOffice x) ∧ (∃ x, occasionsHumility x ∧ ¬ impedesOffice x) := ⟨⟨conditionOne, first⟩, ⟨conditionTwo, other⟩⟩

/-- ST Suppl. 39.3. The result of Paulinus’s act (reply 3). -/
theorem a_charitable_exception_with_a_special_outcome_does_not_establish_a_rule_for_ordinary_cases
    (E : Type)
    (paulinus ordinary : E)
    (groundsOfExceptionalAct canInvokeSameGround : E → Prop)
    (narrative : groundsOfExceptionalAct paulinus)
    (contrastCase : ¬ groundsOfExceptionalAct ordinary)
    (sameGroundRequired : ∀ x, canInvokeSameGround x → groundsOfExceptionalAct x)
    : groundsOfExceptionalAct paulinus ∧ ¬ canInvokeSameGround ordinary := ⟨narrative, fun h => contrastCase (sameGroundRequired ordinary h)⟩

/-- ST Suppl. 39.3. The author’s premise about natural likeness (reply 4). -/
theorem institutional_subjection_fails_the_historical_comparison_if_the_claimed_sign_requires_a_natural_relation
    (E : Type)
    (servitude : E)
    (naturalInTheText signifiesByNature : E → Prop)
    (historicalDistinction : ¬ naturalInTheText servitude)
    (assumedRule : ∀ x, signifiesByNature x → naturalInTheText x)
    : ¬ signifiesByNature servitude := fun h => historicalDistinction (assumedRule servitude h)

/-- ST Suppl. 39.3. The reported legal outcomes (reply 5). -/
theorem the_reported_double_restitution_depends_on_knowledge_in_the_unauthorized_historical_case
    (E : Type)
    (caseAtHand : E)
    (ownerUnaware officialsKnew : E → Prop)
    (assessed payment : E → Nat)
    (facts : ownerUnaware caseAtHand ∧ officialsKnew caseAtHand)
    (medievalRule : ∀ x, ownerUnaware x → officialsKnew x → payment x = 2 * assessed x)
    : payment caseAtHand = assessed caseAtHand + assessed caseAtHand := by
  rw [medievalRule caseAtHand facts.1 facts.2, Nat.two_mul]

/-- ST Suppl. 39.4. The Levites in Exodus (objection 1). -/
theorem the_levitical_example_transfers_to_christian_ministry_only_if_the_two_laws_use_the_same_sign_of_consecration
    (E : Type)
    (oldLaw newLaw : E)
    (compatibleWithOffice : E → Prop)
    (exodus : compatibleWithOffice oldLaw)
    (continuity : ∀ x y, compatibleWithOffice x → compatibleWithOffice y)
    : compatibleWithOffice newLaw := continuity oldLaw newLaw exodus

/-- ST Suppl. 39.4. A judge acting according to office (objection 2). -/
theorem a_just_official_action_fails_to_exclude_irregularity_unless_every_irregularity_is_a_penalty_for_fault
    (E : Type)
    (act : E)
    (justAct culpable createsIrregularity : E → Prop)
    (officialDuty : justAct act)
    (justice : ∀ x, justAct x → ¬ culpable x)
    (penaltyRule : ∀ x, createsIrregularity x → culpable x)
    : ¬ createsIrregularity act := fun h => justice act officialDuty (penaltyRule act h)

/-- ST Suppl. 39.4. A death without moral fault (objection 3). -/
theorem absence_of_fault_prevents_a_penalty_for_fault_without_settling_a_distinct_question_about_ritual_fitness
    (E : Type)
    (event : E)
    (culpable penaltyDue : E → Prop)
    (innocentCase : ¬ culpable event)
    (principle : ∀ x, penaltyDue x → culpable x)
    : ¬ penaltyDue event := fun h => innocentCase (principle event h)

/-- ST Suppl. 39.4. The received canons and custom (contrary argument 1). -/
theorem the_cited_canonical_practice_supplies_a_historical_disciplinary_premise
    (E : Type)
    (caseAtHand : E)
    (coveredByCitedRule barredByPrecept : E → Prop)
    (scope : coveredByCitedRule caseAtHand)
    (rule : ∀ x, coveredByCitedRule x → barredByPrecept x)
    : barredByPrecept caseAtHand := rule caseAtHand scope

/-- ST Suppl. 39.4. Law and sign in the Exodus comparison (reply 1). -/
theorem a_rule_for_the_levitical_minister_does_not_follow_for_the_new_minister_when_the_relation_to_penal_bloodshed_changes
    (E : Type)
    (oldLaw newLaw : E)
    (usesPenaltyOfBlood : E → Prop)
    (first : usesPenaltyOfBlood oldLaw)
    (second : ¬ usesPenaltyOfBlood newLaw)
    : ¬ (∀ x y, usesPenaltyOfBlood x → usesPenaltyOfBlood y) := fun h => second (h oldLaw newLaw first)

/-- ST Suppl. 39.4. Fitness and blame (reply 2). -/
theorem an_irregularity_grounded_in_ritual_fitness_can_attach_to_a_case_without_moral_blame
    (E : Type)
    (judge : E)
    (culpable historicallyIrregular : E → Prop)
    (officialCase : historicallyIrregular judge ∧ ¬ culpable judge)
    : ¬ (∀ x, historicallyIrregular x → culpable x) := fun h => officialCase.2 (h judge officialCase.1)

/-- ST Suppl. 39.4. The sources of imputation (reply 3). -/
theorem an_unintended_death_with_no_unlawful_act_or_negligence_falls_outside_the_articles_imputation_rule
    (E : Type)
    (event : E)
    (unknowingDeath unlawfulAct negligence imputableOnThisGround : E → Prop)
    (accident : unknowingDeath event ∧ ¬ unlawfulAct event ∧ ¬ negligence event)
    (branch : ∀ x, unknowingDeath x → imputableOnThisGround x → unlawfulAct x ∨ negligence x)
    : ¬ imputableOnThisGround event := fun h => (branch event accident.1 h).elim accident.2.1 accident.2.2

end Aquinas.Supplement
