import Scholasticism.Aquinas.SupplementConditionsOfReceipt

namespace Aquinas.Supplement

/-- ST Suppl. 28.1. Public penance and the seal (objection 1). -/
theorem publication_of_a_confessed_fault_by_the_priest_would_be_impermissible_under_the_seal
    (E : Type)
    (solemnAct : E)
    (priestDisclosesConfession lawful : E → Prop)
    (assumedDisclosure : priestDisclosesConfession solemnAct)
    (sealRule : ∀ x, priestDisclosesConfession x → ¬ lawful x)
    : ¬ lawful solemnAct := sealRule solemnAct assumedDisclosure

/-- ST Suppl. 28.1. Where the judgment takes place (objection 2). -/
theorem secrecy_of_the_judgment_would_entail_secrecy_of_performance_only_if_imposition_and_execution_shared_one_visibility
    (E : Type)
    (penance : E)
    (privatelyImposed publiclyPerformed : E → Prop)
    (tribunal : privatelyImposed penance)
    (visibilityTransfer : ∀ x, privatelyImposed x → ¬ publiclyPerformed x)
    : ¬ publiclyPerformed penance := visibilityTransfer penance tribunal

/-- ST Suppl. 28.1. The scope of restoration (objection 3). -/
theorem restoring_every_form_of_dignity_would_conflict_with_the_remaining_disability_after_solemn_penance
    (E : Type)
    (person : E)
    (fullyRestoredInGrace eligibleForClericalPromotion : E → Prop)
    (restored : fullyRestoredInGrace person)
    (subsequentDisability : ¬ eligibleForClericalPromotion person)
    : ¬ (∀ x, fullyRestoredInGrace x → eligibleForClericalPromotion x) := fun h => subsequentDisability (h person restored)

/-- ST Suppl. 28.1. Some solemnity (contrary argument 1). -/
theorem the_general_sacramental_rule_applies_to_penance_only_at_the_level_of_some_solemnity
    (E : Type)
    (penance : E)
    (sacrament : E → Prop)
    (solemnFormOf : E → E → Prop)
    (classification : sacrament penance)
    (generalRule : ∀ x, sacrament x → ∃ rite, solemnFormOf rite x)
    : ∃ rite, solemnFormOf rite penance := generalRule penance classification

/-- ST Suppl. 28.1. The social extent of the remedy (contrary argument 2). -/
theorem a_remedy_addressing_a_public_example_can_also_edify_observers
    (E : Type)
    (remedy : E)
    (publicExample publicCorrection edifiesOthers : E → Prop)
    (commonHarm : publicExample remedy)
    (medicine : ∀ x, publicExample x → publicCorrection x)
    (exampleToOthers : ∀ x, publicCorrection x → edifiesOthers x)
    : edifiesOthers remedy := exampleToOthers remedy (medicine remedy commonHarm)

/-- ST Suppl. 28.1. What observers can infer (reply 1). -/
theorem a_person_doing_penance_for_another_refutes_a_certain_inference_from_the_public_act_to_personal_guilt
    (E F : Type)
    (companion : E)
    (offense : F)
    (performsPenanceFor committed : E → F → Prop)
    (fathers : performsPenanceFor companion offense)
    (innocenceInCase : ¬ committed companion offense)
    : ¬ (∀ x y, performsPenanceFor x y → committed x y) := fun h => innocenceInCase (h companion offense fathers)

/-- ST Suppl. 28.1. Two stages of one penance (reply 2). -/
theorem private_imposition_and_public_execution_of_one_penance_do_not_make_the_two_stages_identical
    (E F : Type)
    (imposition execution : E)
    (penance : F)
    (concerns : E → F → Prop)
    (publiclyVisible : E → Prop)
    (bothStages : concerns imposition penance ∧ concerns execution penance)
    (privateJudgment : ¬ publiclyVisible imposition)
    (publicWork : publiclyVisible execution)
    : imposition ≠ execution ∧ concerns imposition penance ∧ concerns execution penance := ⟨fun h => privateJudgment (h ▸ publicWork), bothStages⟩

/-- ST Suppl. 28.1. Grace and previous dignity (reply 3). -/
theorem restoration_to_grace_is_consistent_with_the_loss_of_a_former_dignity
    (E : Type)
    (penitent : E)
    (inFormerGrace inFormerDignity : E → Prop)
    (grace : inFormerGrace penitent)
    (dignityNotRestored : ¬ inFormerDignity penitent)
    : ¬ (∀ x, inFormerGrace x ↔ inFormerDignity x) := fun h => dignityNotRestored ((h penitent).mp grace)

/-- ST Suppl. 28.2. Comparison with Eucharist and anointing (objection 1). -/
theorem absence_of_an_indelible_character_entails_repeatable_solemnity_only_under_an_unrestricted_analogy
    (E : Type)
    (penance : E)
    (imprintsCharacter repeatableSolemnity : E → Prop)
    (characterless : ¬ imprintsCharacter penance)
    (blanketAnalogy : ∀ x, ¬ imprintsCharacter x → repeatableSolemnity x)
    : repeatableSolemnity penance := blanketAnalogy penance characterless

/-- ST Suppl. 28.2. A later fault of equal gravity (objection 2). -/
theorem a_new_fault_as_grave_as_the_first_reestablishes_its_gravity_condition_without_settling_repeatability
    (E : Type)
    (first laterFault : E)
    (gravity : E → Nat)
    (threshold : Nat)
    (firstGrave : threshold ≤ gravity first)
    (laterAtLeastAsGrave : gravity first ≤ gravity laterFault)
    : threshold ≤ gravity laterFault := Nat.le_trans firstGrave laterAtLeastAsGrave

/-- ST Suppl. 28.2. The expulsion of the first human (contrary argument 1). -/
theorem the_single_expulsion_from_paradise_is_the_exemplar_for_nonrepetition_of_this_solemn_sign
    (E F : Type)
    (rite : E)
    (expulsion : F)
    (signifies : E → F → Prop)
    (occurredOnce : F → Prop)
    (signUsedOnce : E → Prop)
    (figure : signifies rite expulsion)
    (event : occurredOnce expulsion)
    (liturgicalAnalogy : ∀ r e, signifies r e → occurredOnce e → signUsedOnce r)
    : signUsedOnce rite := liturgicalAnalogy rite expulsion figure event

/-- ST Suppl. 28.2. Repetition and what the rite signifies (reply 1). -/
theorem repetition_compatible_with_the_signification_of_one_rite_cannot_settle_the_signification_of_every_rite
    (E : Type)
    (eucharist solemnPenance : E)
    (compatibleWithRepetition : E → Prop)
    (otherSacrament : compatibleWithRepetition eucharist)
    (particularSolemnity : ¬ compatibleWithRepetition solemnPenance)
    : ¬ (∀ x y, compatibleWithRepetition x → compatibleWithRepetition y) := fun h => particularSolemnity (h eucharist solemnPenance otherSacrament)

/-- ST Suppl. 28.2. Renewed penance after a fall (reply 2). -/
theorem a_new_need_for_penance_can_coexist_with_the_nonrepeatability_of_the_earlier_profession
    (E : Type)
    (person : E)
    (owesFurtherPenance mayRepeatSolemnity : E → Prop)
    (newFault : owesFurtherPenance person)
    (previousProfession : ¬ mayRepeatSolemnity person)
    : ¬ (∀ x, owesFurtherPenance x → mayRepeatSolemnity x) := fun h => previousProfession (h person newFault)

/-- ST Suppl. 28.3. A customary detail and eligibility (objection 1). -/
theorem a_ritual_custom_for_men_would_exclude_women_only_if_it_were_required_uniformly_for_every_participant
    (E : Type)
    (candidate : E)
    (mayUndergoRite mayFollowHairCustom : E → Prop)
    (historicalReading : ¬ mayFollowHairCustom candidate)
    (uniformity : ∀ x, mayUndergoRite x → mayFollowHairCustom x)
    : ¬ mayUndergoRite candidate := fun h => historicalReading (uniformity candidate h)

/-- ST Suppl. 28.3. Gravity of a cleric’s offense (objection 2). -/
theorem a_graver_fault_would_imply_the_same_solemn_assignment_only_if_gravity_alone_fixed_the_rite
    (E : Type)
    (lay cleric : E)
    (gravity : E → Nat)
    (receivesSolemnPenance : E → Prop)
    (higher : gravity lay < gravity cleric)
    (first : receivesSolemnPenance lay)
    (hierarchy : ∀ x y, gravity x < gravity y → receivesSolemnPenance x → receivesSolemnPenance y)
    : receivesSolemnPenance cleric := hierarchy lay cleric higher first

/-- ST Suppl. 28.3. The minister of a solemn rite (objection 3). -/
theorem a_power_to_absolve_in_conscience_implies_power_to_impose_the_solemn_rite_only_under_an_office_equivalence
    (E : Type)
    (priest : E)
    (mayAbsolveInConscience mayImposeSolemn : E → Prop)
    (keys : mayAbsolveInConscience priest)
    (disputedScope : ∀ x, mayAbsolveInConscience x → mayImposeSolemn x)
    : mayImposeSolemn priest := disputedScope priest keys

/-- ST Suppl. 28.3. Variation within the historical rite (reply 1). -/
theorem the_same_penitential_rite_can_be_undergone_with_different_observances
    (E : Type)
    (man woman : E)
    (undergoes takesMaleHairObservance : E → Prop)
    (bothEligible : undergoes man ∧ undergoes woman)
    (differentPractice : takesMaleHairObservance man ∧ ¬ takesMaleHairObservance woman)
    : ¬ (∀ x, undergoes x → takesMaleHairObservance x) ∧ undergoes man := ⟨fun h => differentPractice.2 (h woman bothEligible.2), bothEligible.1⟩

/-- ST Suppl. 28.3. Public consideration of the order (reply 2). -/
theorem increased_personal_culpability_can_coexist_with_a_reason_to_withhold_that_public_solemnity
    (E : Type)
    (cleric lay : E)
    (gravity : E → Nat)
    (receivesRite : E → Prop)
    (personalGravity : gravity lay < gravity cleric)
    (layCase : receivesRite lay)
    (publicOffice : ¬ receivesRite cleric)
    : ¬ (∀ x y, gravity x < gravity y → receivesRite x → receivesRite y) := fun h => publicOffice (h lay cleric personalGravity layCase)

/-- ST Suppl. 28.3. Reservation to the bishop (reply 3). -/
theorem a_solemn_measure_reserved_for_the_gravest_cases_requires_the_office_assigned_to_that_level_of_care
    (E F : Type)
    (minister : E)
    (solemnMeasure : F)
    (reservedForGreatest : F → Prop)
    (mayImpose : E → F → Prop)
    (bishop : E → Prop)
    (specialCare : reservedForGreatest solemnMeasure)
    (reservation : ∀ x r, reservedForGreatest r → mayImpose x r → bishop x)
    : mayImpose minister solemnMeasure → bishop minister := reservation minister solemnMeasure specialCare

end Aquinas.Supplement
