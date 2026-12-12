import Scholasticism.Aquinas.SupplementSacredGradesAndSubsidiaryActs

namespace Aquinas.Supplement

/-- ST Suppl. 37.5. A comparison with confirmation (objection 1). -/
theorem the_anointing_in_confirmation_transfers_its_character_effect_to_orders_only_if_the_common_action_has_the_same_function
    (E : Type)
    (confirmation ordination : E)
    (includesUnction characterAtUnction : E → Prop)
    (rites : includesUnction confirmation ∧ includesUnction ordination)
    (confirmationCase : characterAtUnction confirmation)
    (transfer : ∀ x y, includesUnction x → includesUnction y → characterAtUnction x → characterAtUnction y)
    : characterAtUnction ordination := transfer confirmation ordination rites.1 rites.2 confirmationCase

/-- ST Suppl. 37.5. The gift of the Spirit in John (objection 2). -/
theorem reading_johns_gift_of_the_spirit_as_the_entire_priesthood_would_identify_it_with_the_imposition_of_hands_only_by_a_further_liturgical_premise
    (E : Type)
    (ordination : E)
    (entirePowerInGiftOfSpirit characterAtHands : E → Prop)
    (readingOfJohn : entirePowerInGiftOfSpirit ordination)
    (liturgicalTransfer : ∀ x, entirePowerInGiftOfSpirit x → characterAtHands x)
    : characterAtHands ordination := liturgicalTransfer ordination readingOfJohn

/-- ST Suppl. 37.5. Vestment and minister (objection 3). -/
theorem a_blessing_sufficient_for_vestments_is_sufficient_for_ordinands_only_if_the_two_consecrations_share_the_same_end
    (E : Type)
    (vestment ordinand : E)
    (dedicatedToWorship blessingAloneSuffices : E → Prop)
    (both : dedicatedToWorship vestment ∧ dedicatedToWorship ordinand)
    (garment : blessingAloneSuffices vestment)
    (parallel : ∀ x y, dedicatedToWorship x → dedicatedToWorship y → blessingAloneSuffices x → blessingAloneSuffices y)
    : blessingAloneSuffices ordinand := parallel vestment ordinand both.1 both.2 garment

/-- ST Suppl. 37.5. The chalice and the chasuble (objection 4). -/
theorem two_deliveries_would_give_two_characters_only_under_a_one_to_one_rule_between_delivered_items_and_marks
    (E F : Type)
    (chalice vestment : E)
    (markOf : E → F)
    (differentItems : chalice ≠ vestment)
    (oneToOne : ∀ x y, markOf x = markOf y → x = y)
    : markOf chalice ≠ markOf vestment := fun h => differentItems (oneToOne chalice vestment h)

/-- ST Suppl. 37.5. The chalice in two ordinations (objection 5). -/
theorem the_possession_of_a_common_vessel_would_measure_ordinal_proximity_only_if_the_vessels_alone_determined_the_rank
    (E F : Type)
    (priest subdeacon deacon : E)
    (presentedVessel : E → F)
    (moreLikePriest : E → E → Prop)
    (sharedVessel : presentedVessel priest = presentedVessel subdeacon)
    (differentSign : presentedVessel priest ≠ presentedVessel deacon)
    (comparison : ∀ x y, presentedVessel priest = presentedVessel x → presentedVessel priest ≠ presentedVessel y → moreLikePriest x y)
    : moreLikePriest subdeacon deacon := comparison subdeacon deacon sharedVessel differentSign

/-- ST Suppl. 37.5. The acolyte’s name (objection 6). -/
theorem a_familiar_name_derived_from_a_secondary_act_misidentifies_the_character_bearing_act_if_naming_is_taken_as_decisive
    (E : Type)
    (candle : E)
    (namesGrade bestMarksPower : E → Prop)
    (nameOfAcolyte : namesGrade candle)
    (namesDeterminePrincipalUse : ∀ x, namesGrade x → bestMarksPower x)
    : bestMarksPower candle := namesDeterminePrincipalUse candle nameOfAcolyte

/-- ST Suppl. 37.5. The instrument of the principal act (contrary argument 1). -/
theorem the_moment_assigned_to_character_follows_the_conferral_of_the_power_for_the_principal_eucharistic_act
    (E : Type)
    (delivery : E)
    (givesConsecratingPower confersPriestlyCharacter : E → Prop)
    (historicalRite : givesConsecratingPower delivery)
    (principalAct : ∀ x, givesConsecratingPower x → confersPriestlyCharacter x)
    : confersPriestlyCharacter delivery := principalAct delivery historicalRite

/-- ST Suppl. 37.5. The external object of an office (reply 1). -/
theorem confirmation_and_orders_differ_with_respect_to_an_office_over_external_material
    (E : Type)
    (confirmation priesthood : E)
    (grantsExternalMaterialOffice : E → Prop)
    (difference : ¬ grantsExternalMaterialOffice confirmation ∧ grantsExternalMaterialOffice priesthood)
    : confirmation ≠ priesthood := fun h => difference.1 (h ▸ difference.2)

/-- ST Suppl. 37.5. Two commissions in the Gospel histories (reply 2). -/
theorem the_supper_and_the_postresurrection_commission_can_mark_distinct_functions_in_the_priestly_office
    (E F : Type)
    (supper resurrection : E)
    (consecration binding : F)
    (grantsAt : E → F → Prop)
    (chronology : supper ≠ resurrection)
    (powers : grantsAt supper consecration ∧ grantsAt resurrection binding)
    (distinctActs : consecration ≠ binding)
    : ∃ t u x y, t ≠ u ∧ x ≠ y ∧ grantsAt t x ∧ grantsAt u y := ⟨supper, resurrection, consecration, binding, chronology, distinctActs, powers⟩

/-- ST Suppl. 37.5. What a vestment requires (reply 3). -/
theorem a_garment_whose_entire_consecration_is_dedication_has_a_different_requirement_from_a_recipient_of_power
    (E : Type)
    (garment candidate : E)
    (needsOnlyDedication gainsOffice : E → Prop)
    (garmentUse : needsOnlyDedication garment)
    (conferral : gainsOffice candidate)
    (officeBeyondDedication : ∀ x, gainsOffice x → ¬ needsOnlyDedication x)
    : needsOnlyDedication garment ∧ ¬ needsOnlyDedication candidate := ⟨garmentUse, officeBeyondDedication candidate conferral⟩

/-- ST Suppl. 37.5. The meaning of the vestment (reply 4). -/
theorem a_sign_of_fitness_does_not_confer_character_if_the_constitutive_sign_must_specify_transmitted_power
    (E : Type)
    (vestment : E)
    (signifiesFitness signifiesPower confersCharacter : E → Prop)
    (garment : signifiesFitness vestment ∧ ¬ signifiesPower vestment)
    (requisite : ∀ x, confersCharacter x → signifiesPower x)
    : signifiesFitness vestment ∧ ¬ confersCharacter vestment := ⟨garment.1, fun h => garment.2 (requisite vestment h)⟩

/-- ST Suppl. 37.5. The deacon’s intermediate service (reply 5). -/
theorem an_intermediate_grade_can_act_on_the_contents_through_a_vessel_without_the_priests_direct_act_or_the_subdeacons_vessel_only_act
    (E : Type)
    (priest deacon subdeacon : E)
    (directlyActsOnContents servesContentsInVessel actsOnVessel : E → Prop)
    (priestly : directlyActsOnContents priest)
    (middle : servesContentsInVessel deacon ∧ ¬ directlyActsOnContents deacon)
    (lowest : actsOnVessel subdeacon ∧ ¬ servesContentsInVessel subdeacon)
    : priest ≠ deacon ∧ deacon ≠ subdeacon := ⟨fun h => middle.2 (h ▸ priestly), fun h => lowest.2 (h ▸ middle.1)⟩

/-- ST Suppl. 37.5. Familiar action and principal action (reply 6). -/
theorem the_acolytes_principal_work_can_be_assigned_to_the_cruet_while_the_grade_takes_its_common_name_from_the_light
    (E : Type)
    (cruet candle : E)
    (namesGrade signOfPrincipalAct : E → Prop)
    (familiar : namesGrade candle ∧ ¬ signOfPrincipalAct candle)
    (principal : signOfPrincipalAct cruet)
    : ¬ (∀ x, namesGrade x → signOfPrincipalAct x) ∧ signOfPrincipalAct cruet := ⟨fun h => familiar.2 (h candle familiar.1), principal⟩

end Aquinas.Supplement
