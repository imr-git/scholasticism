import Scholasticism.Aquinas.SupplementOathsAndPresumptions

namespace Aquinas.Supplement

/-- ST Suppl. 47.1. The freedom of choice (objection 1). -/
theorem exclusion_of_absolute_coercion_from_acts_of_free_choice_applies_to_consent
    (E : Type)
    (consent : E)
    (actOfFreeChoice absolutelyCompelled : E → Prop)
    (will : actOfFreeChoice consent)
    (freedom : ∀ x, actOfFreeChoice x → ¬ absolutelyCompelled x)
    : ¬ absolutelyCompelled consent := freedom consent will

/-- ST Suppl. 47.1. The source of a forced action (objection 2). -/
theorem a_principle_wholly_external_to_the_patient_is_incompatible_with_an_act_originating_in_their_will
    (E : Type)
    (assent : E)
    (internalContribution externallyForced : E → Prop)
    (interior : internalContribution assent)
    (definitionBySource : ∀ x, externallyForced x → ¬ internalContribution x)
    : ¬ externallyForced assent := fun h => definitionBySource assent h interior

/-- ST Suppl. 47.1. What cannot be avoided (objection 3). -/
theorem augustines_rule_on_unavoidable_acts_excludes_fault_in_an_absolutely_irresistible_event
    (E : Type)
    (event : E)
    (absolutelyForced avoidable culpable : E → Prop)
    (juristicForce : absolutelyForced event)
    (irresistible : ∀ x, absolutelyForced x → ¬ avoidable x)
    (augustine : ∀ x, culpable x → avoidable x)
    : ¬ culpable event := fun h => irresistible event juristicForce (augustine event h)

/-- ST Suppl. 47.1. Domination and self-direction (objection 4). -/
theorem a_dominating_force_excludes_free_consent_under_the_description_that_removes_the_agents_own_direction
    (E : Type)
    (event : E)
    (heldWithinAnotherBounds selfDirected freeConsent : E → Prop)
    (ciceronianForce : heldWithinAnotherBounds event)
    (domination : ∀ x, heldWithinAnotherBounds x → ¬ selfDirected x)
    (will : ∀ x, freeConsent x → selfDirected x)
    : ¬ freeConsent event := fun h => domination event ciceronianForce (will event h)

/-- ST Suppl. 47.1. An impediment attested by the Master (contrary argument 1). -/
theorem an_impediment_that_actually_blocks_a_marriage_must_be_possible
    (E : Type)
    (caseAtIssue : E)
    (blocksMarriage possibleUnderFear : E → Prop)
    (lombard : blocksMarriage caseAtIssue)
    (occurrence : ∀ x, blocksMarriage x → possibleUnderFear x)
    : ∃ x, possibleUnderFear x := ⟨caseAtIssue, occurrence caseAtIssue lombard⟩

/-- ST Suppl. 47.1. Rescission of a contract under duress (contrary argument 2). -/
theorem the_practice_of_contractual_rescission_supplies_a_case_of_choice_under_fear
    (E : Type)
    (agreement : E)
    (rescindedForFear involvesChoiceUnderFear : E → Prop)
    (legalCase : rescindedForFear agreement)
    (interpretation : ∀ x, rescindedForFear x → involvesChoiceUnderFear x)
    : ∃ x, involvesChoiceUnderFear x := ⟨agreement, interpretation agreement legalCase⟩

/-- ST Suppl. 47.2. Fearlessness and disturbance (objection 1). -/
theorem steadfastness_would_exclude_all_fear_if_it_amounted_to_the_absence_of_any_apprehension_of_danger
    (E : Type)
    (person : E)
    (steadfast troubled afraid : E → Prop)
    (character : steadfast person)
    (fearlessReading : ∀ x, steadfast x → ¬ troubled x)
    (definitionByAffect : ∀ x, afraid x → troubled x)
    : ¬ afraid person := fun h => fearlessReading person character (definitionByAffect person h)

/-- ST Suppl. 47.2. Death in the ranking of fearful things (objection 2). -/
theorem enduring_the_greatest_fear_would_exclude_response_to_lesser_dangers_only_under_a_uniform_dominance_rule
    (E : Type)
    (death lesser : E)
    (rank : E → Nat)
    (influencesChoice : E → Prop)
    (comparison : rank lesser ≤ rank death)
    (endurance : ¬ influencesChoice death)
    (dominance : ∀ x y, rank x ≤ rank y → influencesChoice x → influencesChoice y)
    : ¬ influencesChoice lesser := fun h => endurance (dominance lesser death comparison h)

/-- ST Suppl. 47.2. Fear for one’s reputation (objection 3). -/
theorem excluding_loss_of_reputation_as_a_ground_for_relief_excludes_other_harms_only_if_their_practical_character_is_the_same
    (E : Type)
    (disgrace otherDanger : E)
    (qualifies : E → Prop)
    (noLessWeight : E → E → Prop)
    (fame : ¬ qualifies disgrace)
    (normativeRanking : noLessWeight disgrace otherDanger)
    (monotone : ∀ x y, noLessWeight x y → qualifies y → qualifies x)
    : ¬ qualifies otherDanger := fun h => fame (monotone disgrace otherDanger normativeRanking h)

/-- ST Suppl. 47.2. Whether a promise under fear is a lie (objection 4). -/
theorem a_steadfast_persons_refusal_of_sin_excludes_every_promise_under_fear_only_if_all_such_promises_are_lies
    (E : Type)
    (steadfastPerson : E)
    (promisesUnderFear lies : E → Prop)
    (character : ¬ lies steadfastPerson)
    (identification : ∀ x, promisesUnderFear x → lies x)
    : ¬ promisesUnderFear steadfastPerson := fun h => character (identification steadfastPerson h)

/-- ST Suppl. 47.2. Abraham and Isaac in Genesis (contrary argument 1). -/
theorem the_scriptural_examples_of_abraham_and_isaac_refute_a_universal_incompatibility_of_fear_and_constancy
    (E : Type)
    (abraham isaac : E)
    (steadfast affectedByFear : E → Prop)
    (patriarchs : steadfast abraham ∧ steadfast isaac)
    (narratives : affectedByFear abraham ∧ affectedByFear isaac)
    : (∃ x, steadfast x ∧ affectedByFear x) ∧ ¬ (∀ x, steadfast x → ¬ affectedByFear x) := ⟨⟨abraham, patriarchs.1, narratives.1⟩, fun h => h isaac patriarchs.2 narratives.2⟩

/-- ST Suppl. 47.2. Jettisoning cargo in danger (contrary argument 2). -/
theorem the_steadfast_sailors_choice_under_threat_exemplifies_fear_affecting_a_deliberate_act
    (E : Type)
    (sailor : E)
    (steadfast choosesToAvoidShipwreck influencedByFear : E → Prop)
    (character : steadfast sailor)
    (jettison : choosesToAvoidShipwreck sailor)
    (explanation : ∀ x, choosesToAvoidShipwreck x → influencedByFear x)
    : ∃ x, steadfast x ∧ influencedByFear x := ⟨sailor, character, explanation sailor jettison⟩

def steadfastGroundToYield (acceptedLoss threatenedLoss : Nat) (credible : Bool) : Prop :=
  credible = true ∧ acceptedLoss < threatenedLoss

theorem credible_danger_and_a_strictly_lesser_loss_jointly_distinguish_the_steadfast_case_from_rashness_and_obstinacy
    (lesser greater : Nat) (ordered : lesser < greater) :
    steadfastGroundToYield lesser greater true ∧
    ¬ steadfastGroundToYield greater lesser true ∧
    ¬ steadfastGroundToYield lesser greater false := by
  exact ⟨⟨rfl, ordered⟩, fun h => Nat.lt_asymm ordered h.2, fun h => Bool.noConfusion h.1⟩

/-- ST Suppl. 47.2. Fearing what one ought, when one ought (reply 1). -/
theorem the_absence_of_misplaced_fear_permits_fear_on_an_appropriate_occasion
    (E : Type)
    (occasion : E)
    (feared fitting : E → Prop)
    (present : feared occasion)
    (discipline : ∀ t, feared t → fitting t)
    : (∃ t, fitting t ∧ feared t) ∧ ¬ (∃ t, feared t ∧ ¬ fitting t) := ⟨⟨occasion, discipline occasion present, present⟩, fun h => h.elim (fun x hx => hx.2 (discipline x hx.1))⟩

/-- ST Suppl. 47.2. Different orders of harm (reply 2). -/
theorem a_steadfast_person_can_refuse_moral_wrong_while_accepting_a_lesser_temporal_loss_to_avoid_greater_harm
    (E : Type)
    (minorTemporal seriousTemporal wrongdoing : E)
    (harm : E → Nat)
    (temporalOrder : harm minorTemporal < harm seriousTemporal)
    (moralPriority : harm seriousTemporal < harm wrongdoing)
    : harm minorTemporal < harm seriousTemporal ∧ ¬ harm wrongdoing < harm seriousTemporal := ⟨temporalOrder, Nat.not_lt_of_ge (Nat.le_of_lt moralPriority)⟩

/-- ST Suppl. 47.2. An injury and its remedy (reply 3). -/
theorem great_weight_alone_does_not_establish_the_cited_legal_ground_when_the_loss_is_considered_readily_remediable
    (E : Type)
    (lossOfFame : E)
    (grave readilyRemediable recognizedGround : E → Prop)
    (valuation : grave lossOfFame ∧ readilyRemediable lossOfFame)
    (legalTest : ∀ x, recognizedGround x → ¬ readilyRemediable x)
    : grave lossOfFame ∧ ¬ recognizedGround lossOfFame := ⟨valuation.1, fun h => legalTest lossOfFame h valuation.2⟩

/-- ST Suppl. 47.2. Intention at the time of the promise (reply 4). -/
theorem a_present_intention_to_give_and_a_later_appeal_for_restitution_can_both_be_true
    (E : Type)
    (giver : E)
    (intendsToGive intendsToAppeal presentLie : E → Prop)
    (gift : intendsToGive giver)
    (laterAppeal : intendsToAppeal giver)
    (lie : ∀ x, presentLie x → ¬ intendsToGive x)
    : intendsToAppeal giver ∧ ¬ presentLie giver := ⟨laterAppeal, fun h => lie giver h gift⟩

/-- ST Suppl. 47.3. Intention in baptism and consent in marriage (objection 1). -/
theorem the_baptismal_comparison_transfers_validity_only_if_intention_and_marital_consent_have_the_same_causal_role
    (E : Type)
    (baptism marriage : E)
    (validUnderFear sameRoleAsBaptism : E → Prop)
    (baptismCase : validUnderFear baptism)
    (parallel : sameRoleAsBaptism marriage)
    (analogy : ∀ x, sameRoleAsBaptism x → validUnderFear baptism → validUnderFear x)
    : validUnderFear marriage := analogy marriage parallel baptismCase

/-- ST Suppl. 47.3. Some voluntariness or complete voluntariness (objection 2). -/
theorem mixed_choice_yields_a_marital_bond_only_if_some_voluntariness_always_suffices
    (E : Type)
    (choice : E)
    (voluntaryInSomeRespect sufficientForMarriage : E → Prop)
    (mixedChoice : voluntaryInSomeRespect choice)
    (adequacy : ∀ x, voluntaryInSomeRespect x → sufficientForMarriage x)
    : sufficientForMarriage choice := adequacy choice mixedChoice

/-- ST Suppl. 47.3. Counsel and the appearance of evil (objection 3). -/
theorem counsel_to_remain_establishes_an_existing_bond_only_if_the_counsel_has_no_prudential_basis_other_than_validity
    (E : Type)
    (caseAtIssue : E)
    (counseledToRemain validBond : E → Prop)
    (supposedCounsel : counseledToRemain caseAtIssue)
    (soleReason : ∀ x, counseledToRemain x → validBond x)
    : validBond caseAtIssue := soleReason caseAtIssue supposedCounsel

/-- ST Suppl. 47.3. The decretal on coercion (contrary argument 1). -/
theorem a_decretals_rule_for_joint_consent_excludes_an_agreement_when_grave_coercion_impairs_the_required_freedom
    (E : Type)
    (union : E)
    (graveCoercion freeMutualConsent trueMarriage : E → Prop)
    (fear : graveCoercion union)
    (decretal : ∀ x, graveCoercion x → ¬ freeMutualConsent x)
    (requirement : ∀ x, trueMarriage x → freeMutualConsent x)
    : ¬ trueMarriage union := fun h => decretal union fear (requirement union h)

/-- ST Suppl. 47.3. The freedom of love in the spousal image (contrary argument 2). -/
theorem the_sign_of_a_union_in_free_love_excludes_a_bond_imposed_contrary_to_that_freedom
    (E : Type)
    (candidate : E)
    (sacramentalSign freeUnion gravelyCoerced : E → Prop)
    (compulsion : gravelyCoerced candidate)
    (meaning : ∀ x, sacramentalSign x → freeUnion x)
    (opposition : ∀ x, gravelyCoerced x → ¬ freeUnion x)
    : ¬ sacramentalSign candidate := fun h => opposition candidate compulsion (meaning candidate h)

/-- ST Suppl. 47.3. Why the author rejects an external-only account. -/
theorem actual_inward_choice_can_be_presumed_under_grave_fear_while_its_force_for_a_perpetual_bond_is_rejected
    (E : Type)
    (caseAtIssue : E)
    (inwardAssent graveFear rescindable perpetual valid : E → Prop)
    (presumedAssent : inwardAssent caseAtIssue)
    (fear : graveFear caseAtIssue)
    (rescission : ∀ x, graveFear x → rescindable x)
    (instability : ∀ x, rescindable x → ¬ perpetual x)
    (required : ∀ x, valid x → perpetual x)
    : inwardAssent caseAtIssue ∧ ¬ valid caseAtIssue := ⟨presumedAssent, fun h => instability caseAtIssue (rescission caseAtIssue fear) (required caseAtIssue h)⟩

/-- ST Suppl. 47.3. The two causal roles (reply 1). -/
theorem a_distinction_between_eliciting_an_act_and_efficiently_making_the_bond_breaks_the_baptismal_analogy
    (E : Type)
    (baptismalIntention maritalConsent : E)
    (elicitsAction efficientOfSacrament : E → Prop)
    (baptism : elicitsAction baptismalIntention ∧ ¬ efficientOfSacrament baptismalIntention)
    (marriage : efficientOfSacrament maritalConsent)
    : (∃ x, elicitsAction x ∧ ¬ efficientOfSacrament x) ∧ (∃ x, efficientOfSacrament x) := ⟨⟨baptismalIntention, baptism⟩, ⟨maritalConsent, marriage⟩⟩

/-- ST Suppl. 47.3. The degree of freedom required (reply 2). -/
theorem a_mixed_choice_under_grave_fear_can_be_voluntary_in_a_respect_while_lacking_the_freedom_required_for_a_perpetual_bond
    (E : Type)
    (choice : E)
    (partlyVoluntary fullyVoluntary sufficientForMarriage : E → Prop)
    (mixed : partlyVoluntary choice ∧ ¬ fullyVoluntary choice)
    (perpetuity : ∀ x, sufficientForMarriage x → fullyVoluntary x)
    : partlyVoluntary choice ∧ ¬ sufficientForMarriage choice := ⟨mixed.1, fun h => mixed.2 (perpetuity choice h)⟩

/-- ST Suppl. 47.3. The qualification on advice to remain (reply 3). -/
theorem the_absence_of_further_danger_removes_the_stated_occasion_for_counsel_and_leaves_no_fault_from_nonperformance_of_the_extorted_promise
    (E : Type)
    (caseAtIssue : E)
    (dangerFromDissolution counselToRemain faultForNonperformance willinglyPromised : E → Prop)
    (ordinaryCase : ¬ dangerFromDissolution caseAtIssue ∧ ¬ willinglyPromised caseAtIssue)
    (counselRule : ∀ x, counselToRemain x → dangerFromDissolution x)
    (faultRule : ∀ x, faultForNonperformance x → willinglyPromised x)
    : ¬ counselToRemain caseAtIssue ∧ ¬ faultForNonperformance caseAtIssue := ⟨fun h => ordinaryCase.1 (counselRule caseAtIssue h), fun h => ordinaryCase.2 (faultRule caseAtIssue h)⟩

end Aquinas.Supplement
