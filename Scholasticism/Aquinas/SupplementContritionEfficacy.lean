import Scholasticism.Aquinas.SupplementContritionDuration

namespace Aquinas.Supplement

/-- ST Suppl. 5.1. Does divine prerogative exclude every human contribution? (objection 1). -/
theorem exclusive_principal_agency_would_exclude_a_human_disposition_only_if_all_causation_were_principal
    (E : Type)
    (god human : E)
    (causesPardon principallyCausesPardon : E → Prop)
    (distinct : human ≠ god)
    (divinePrerogative : ∀ x, principallyCausesPardon x → x = god)
    (proposedReduction : ∀ x, causesPardon x → principallyCausesPardon x)
    : ¬ causesPardon human := fun h => distinct (divinePrerogative human (proposedReduction human h))

/-- ST Suppl. 5.1. An objection from the order of virtue and remission (objection 2). -/
theorem a_strict_temporal_order_would_exclude_a_virtues_act_as_cause_of_prior_remission
    (remission virtue actOfVirtue : Nat)
    (priority : remission < virtue)
    (elicitation : virtue ≤ actOfVirtue)
    : ¬ actOfVirtue ≤ remission := Nat.not_le_of_gt (Nat.lt_of_lt_of_le priority elicitation)

/-- ST Suppl. 5.1. Refraining before confession (objection 3). -/
theorem the_objection_from_communion_assumes_that_unforgiven_guilt_is_its_only_possible_obstacle
    (E : Type)
    (penitent : E)
    (shouldRefrain guiltRemains : E → Prop)
    (beforeConfession : shouldRefrain penitent)
    (exclusivity : ∀ x, shouldRefrain x → guiltRemains x)
    : guiltRemains penitent := exclusivity penitent beforeConfession

/-- ST Suppl. 5.1. The sacrifice of a contrite heart (contrary argument 1). -/
theorem the_gloss_on_the_contrite_spirit_supports_a_relation_between_contrition_and_loosing_sins
    (E : Type)
    (act : E)
    (contriteHeart isSacrificeOfPardon sinsLoosedIn : E → Prop)
    (contrition : contriteHeart act)
    (psalmGloss : ∀ x, contriteHeart x → isSacrificeOfPardon x)
    (significance : ∀ x, isSacrificeOfPardon x → sinsLoosedIn x)
    : sinsLoosedIn act := significance act (psalmGloss act contrition)

/-- ST Suppl. 5.1. Disordered love and sorrow from charity (second contrary argument in the Leonine edition; XML argument 4). -/
theorem the_contrary_arguments_second_route_opposes_disordered_love_to_sorrow_from_charity
    (E : Type)
    (contrition : E)
    (proceedsFromOrderedLove opposesWrongElection canUndoFault : E → Prop)
    (charity : proceedsFromOrderedLove contrition)
    (contrastOfHabits : ∀ x, proceedsFromOrderedLove x → opposesWrongElection x)
    (therapeuticOpposition : ∀ x, opposesWrongElection x → canUndoFault x)
    : canUndoFault contrition := therapeuticOpposition contrition (contrastOfHabits contrition charity)

/-- ST Suppl. 5.1. The orders of causation (reply 1). -/
theorem an_instrumental_or_dispositive_contribution_is_compatible_with_one_principal_forgiver
    (E : Type)
    (god penitent : E)
    (principal instrumentalOrDispositive : E → Prop)
    (firstCause : principal god)
    (unique : ∀ x, principal x → x = god)
    (humanContribution : instrumentalOrDispositive penitent)
    (difference : penitent ≠ god)
    : principal god ∧ instrumentalOrDispositive penitent ∧ ¬ principal penitent := ⟨firstCause, humanContribution, fun h => difference (unique penitent h)⟩

/-- ST Suppl. 5.1. Two orders of precedence (reply 2). -/
theorem priority_in_one_explanatory_order_can_coexist_with_posteriority_in_another
    (E : Type)
    (remission grace : E)
    (recipientOrder agentOrder : E → Nat)
    (firstRespect : recipientOrder remission < recipientOrder grace)
    (otherRespect : agentOrder grace < agentOrder remission)
    : ¬ (∀ x y, recipientOrder x < recipientOrder y → agentOrder x < agentOrder y) := fun h => Nat.lt_asymm otherRespect (h remission grace firstRespect)

/-- ST Suppl. 5.1. The two respects of remission (reply 3). -/
theorem pardon_before_god_and_ecclesial_administration_can_have_different_conditions
    (E : Type)
    (penitent : E)
    (pardonedBeforeGod reconciledByMinister mayApproach : E → Prop)
    (interior : pardonedBeforeGod penitent)
    (ministerialStage : ¬ reconciledByMinister penitent)
    (administration : ∀ x, mayApproach x → reconciledByMinister x)
    : pardonedBeforeGod penitent ∧ ¬ mayApproach penitent := ⟨interior, fun h => ministerialStage (administration penitent h)⟩

/-- ST Suppl. 5.2. A continuing duty after contrition (objection 1). -/
theorem the_continued_duty_of_confession_would_establish_a_remaining_debt_only_under_an_exclusive_purpose
    (E : Type)
    (penitent : E)
    (owesConfession remainingDebt : E → Prop)
    (ongoingDuty : owesConfession penitent)
    (exclusivePurpose : ∀ x, owesConfession x → remainingDebt x)
    : remainingDebt penitent := exclusivePurpose penitent ongoingDuty

/-- ST Suppl. 5.2. The bodily instrument of the fault (objection 2). -/
theorem the_claim_that_penalty_must_reach_the_bodily_member_requires_a_further_premise_about_interior_sorrow
    (E : Type)
    (fault : E)
    (bodilyParticipation reachesMember penallyDischarged : E → Prop)
    (embodied : bodilyParticipation fault)
    (reparation : ∀ x, bodilyParticipation x → penallyDischarged x → reachesMember x)
    (interiorOnly : ¬ reachesMember fault)
    : ¬ penallyDischarged fault := fun h => interiorOnly (reparation fault embodied h)

/-- ST Suppl. 5.2. A finite sorrow and an infinite penalty (objection 3). -/
theorem a_finite_intensity_would_exclude_an_unlimited_effect_only_under_a_common_bound_on_efficacy
    (E : Type)
    (contrition : E)
    (finiteIntensity unrestrictedEfficacy : E → Prop)
    (intensity : finiteIntensity contrition)
    (bound : ∀ x, finiteIntensity x → ¬ unrestrictedEfficacy x)
    : ¬ unrestrictedEfficacy contrition := bound contrition intensity

/-- ST Suppl. 5.2. The heart’s affection and the thief (contrary argument 1). -/
theorem the_penitent_thief_provides_a_witness_against_universal_delay_before_paradise
    (E : Type)
    (thief : E)
    (penitent enteredThatDay stillOwedInterveningPenalty : E → Prop)
    (repentance : penitent thief)
    (promise : enteredThatDay thief)
    (immediacy : ∀ x, enteredThatDay x → ¬ stillOwedInterveningPenalty x)
    : ¬ (∀ x, penitent x → stillOwedInterveningPenalty x) := fun h => immediacy thief promise (h thief repentance)

/-- ST Suppl. 5.2. Knowledge, purpose and the precept (reply 1). -/
theorem uncertainty_about_sufficiency_and_an_outstanding_precept_can_remain_after_a_complete_remission
    (E : Type)
    (penitent : E)
    (actuallyCleared knowsFullyCleared enjoinedConfession owesConfession : E → Prop)
    (actual : actuallyCleared penitent)
    (uncertainty : ¬ knowsFullyCleared penitent)
    (precept : enjoinedConfession penitent)
    (duty : ∀ x, enjoinedConfession x → owesConfession x)
    : actuallyCleared penitent ∧ ¬ knowsFullyCleared penitent ∧ owesConfession penitent := ⟨actual, uncertainty, duty penitent precept⟩

/-- ST Suppl. 5.2. The extension of sorrow to bodily effects (reply 2). -/
theorem interior_sorrow_can_be_expressed_in_bodily_affection
    (E : Type)
    (act : E)
    (originatesInHeart affectsBody : E → Prop)
    (interior : originatesInHeart act)
    (overflow : affectsBody act)
    : ¬ (∀ x, originatesInHeart x → ¬ affectsBody x) := fun h => h act interior overflow

/-- ST Suppl. 5.2. Intensity and borrowed efficacy (reply 3). -/
theorem an_act_can_have_finite_intensity_and_efficacy_received_from_an_unlimited_principle
    (E : Type)
    (act : E)
    (finiteIntensity formedByCharity sufficientForDebt : E → Prop)
    (experiencedLimit : finiteIntensity act)
    (formation : formedByCharity act)
    (power : ∀ x, formedByCharity x → sufficientForDebt x)
    : finiteIntensity act ∧ sufficientForDebt act := ⟨experiencedLimit, power act formation⟩

/-- ST Suppl. 5.3. A comparison with bodily medicines (objection 1). -/
theorem the_medical_analogy_requires_the_spiritual_remedy_to_have_a_proportionately_limited_power
    (E : Type)
    (slightRepentance : E)
    (meetsSmallNeed meetsGreatNeed : E → Prop)
    (smallRemedy : meetsSmallNeed slightRepentance)
    (analogy : ∀ x, meetsSmallNeed x → ¬ meetsGreatNeed x)
    : ¬ meetsGreatNeed slightRepentance := analogy slightRepentance smallRemedy

/-- ST Suppl. 5.3. An argument from what is due (objection 2). -/
theorem a_below_threshold_grief_would_fail_if_due_contrition_were_a_condition_of_remission
    (E : Type)
    (act : E)
    (proportionate clearsFault : E → Prop)
    (tooLittle : ¬ proportionate act)
    (requirement : ∀ x, clearsFault x → proportionate x)
    : ¬ clearsFault act := fun h => tooLittle (requirement act h)

/-- ST Suppl. 5.3. The incompatibility with sanctifying grace (contrary argument 1). -/
theorem every_genuinely_graced_contrition_excludes_unremitted_mortal_fault
    (E F : Type)
    (genuineContrition sanctifyingGrace : E → Prop)
    (retainsMortal : E → F → Prop)
    (formation : ∀ x, genuineContrition x → sanctifyingGrace x)
    (mutualExclusion : ∀ x f, retainsMortal x f → ¬ sanctifyingGrace x)
    : ∀ x f, genuineContrition x → ¬ retainsMortal x f := fun x f h hf => mutualExclusion x f hf (formation x h)

/-- ST Suppl. 5.3. The efficacy of spiritual medicine (reply 1). -/
theorem the_infinite_source_of_spiritual_medicine_blocks_the_transfer_of_a_bodily_limit
    (E F : Type)
    (remedy : E)
    (smallFault graveFault : F)
    (effectiveFor : E → F → Prop)
    (sharesDivinePower : E → Prop)
    (sourceOfPower : sharesDivinePower remedy)
    (scope : ∀ x y, sharesDivinePower x → effectiveFor x y)
    : effectiveFor remedy smallFault ∧ effectiveFor remedy graveFault := ⟨scope remedy smallFault sourceOfPower, scope remedy graveFault sourceOfPower⟩

/-- ST Suppl. 5.3. A comparison within and across persons (reply 2). -/
theorem comparative_duties_within_one_person_do_not_set_a_uniform_intensity_threshold_across_people
    (firstLesser firstGreater secondGreater : Nat)
    (withinPerson : firstLesser < firstGreater)
    (betweenPersons : secondGreater = firstLesser)
    : secondGreater < firstGreater := by simpa [betweenPersons] using withinPerson

end Aquinas.Supplement
