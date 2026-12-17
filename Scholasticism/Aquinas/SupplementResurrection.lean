import Scholasticism.Aquinas.SupplementSeparatedSouls

namespace Aquinas.Supplement

/-- ST Suppl. 73.1. Signs and chronological knowledge. -/
theorem a_sign_of_judgment_does_not_by_itself_date_the_event
    (E : Type)
    (portent : E)
    (marksComing determinesDate : E → Prop)
    (sign : marksComing portent)
    (uncertain : ¬ determinesDate portent)
    : ¬ (∀ x, marksComing x → determinesDate x) := fun h => uncertain (h portent sign)

/-- ST Suppl. 73.2. The moment of the appearance and the preceding time. -/
theorem prior_obscuration_and_later_radiance_need_not_conflict
    (E : Type)
    (earlier later : E)
    (dark radiant : E → Prop)
    (sign : dark earlier)
    (manifestation : radiant later)
    (excluded : ∀ t, radiant t → ¬ dark t)
    : dark earlier ∧ ¬ dark later := ⟨sign, excluded later manifestation⟩

/-- ST Suppl. 73.3. The powers of heaven. -/
theorem cessation_of_an_office_can_explain_the_shaking_of_powers
    (E : Type)
    (angel : E)
    (formerOfficeCeases changeInEffect disappears : E → Prop)
    (endOfOffice : formerOfficeCeases angel)
    (interpretation : ∀ x, formerOfficeCeases x → changeInEffect x)
    (subsistence : ¬ disappears angel)
    : changeInEffect angel ∧ ¬ disappears angel := ⟨interpretation angel endOfOffice, subsistence⟩

/-- ST Suppl. 74.1. Purification as preparation for renewal. -/
theorem a_world_ordered_to_glorified_humanity_requires_a_fitting_disposition
    (E : Type)
    (world : E)
    (ordainedToRenewal bearsContraryDispositions needsPurification : E → Prop)
    (endState : ordainedToRenewal world)
    (imperfection : bearsContraryDispositions world)
    (preparation : ∀ x, ordainedToRenewal x → bearsContraryDispositions x → needsPurification x)
    : needsPurification world := preparation world endState imperfection

/-- ST Suppl. 74.2. Selecting a purifying instrument. -/
theorem the_choice_of_fire_rest_on_two_distinct_claims_about_its_fitness
    (E : Type)
    (fire : E)
    (comparativelyUnaffected effectiveAtSeparating suitableInstrument : E → Prop)
    (remoteness : comparativelyUnaffected fire)
    (activity : effectiveAtSeparating fire)
    (fitness : ∀ x, comparativelyUnaffected x → effectiveAtSeparating x → suitableInstrument x)
    : suitableInstrument fire := fitness fire remoteness activity

/-- ST Suppl. 74.3. The nature of the final fire. -/
theorem a_distinct_instrumental_use_does_not_require_a_distinct_species_of_fire
    (E : Type)
    (ordinary finalFire : E)
    (kind : E → E)
    (commonNature : E)
    (finalOffice : E → Prop)
    (first : kind ordinary = commonNature)
    (second : kind finalFire = commonNature)
    (commission : finalOffice finalFire)
    : kind finalFire = kind ordinary ∧ finalOffice finalFire := ⟨second.trans first.symm, commission⟩

/-- ST Suppl. 74.4. The celestial bodies in the source’s cosmology. -/
theorem stopping_heavenly_motion_and_elemental_purification_are_different
    (E : Type)
    (heaven : E)
    (hasElementalContrary cleansedByFire motionCeases : E → Prop)
    (cosmology : ¬ hasElementalContrary heaven)
    (purpose : ∀ x, cleansedByFire x → hasElementalContrary x)
    (cessation : motionCeases heaven)
    : motionCeases heaven ∧ ¬ cleansedByFire heaven := ⟨cessation, fun h => cosmology (purpose heaven h)⟩

/-- ST Suppl. 74.5. Substance and adventitious dispositions. -/
theorem an_element_can_remain_after_a_corruptive_disposition_is_removed
    (E : Type)
    (element : E)
    (retainsNature hasAdventitiousDisposition remains : E → Prop)
    (nature : retainsNature element)
    (purged : ¬ hasAdventitiousDisposition element)
    (persistence : ∀ x, retainsNature x → remains x)
    : remains element ∧ ¬ hasAdventitiousDisposition element := ⟨persistence element nature, purged⟩

/-- ST Suppl. 74.6. The proposed extent of the conflagration. -/
theorem a_purification_directed_to_human_habitation_has_a_limited_scope
    (E : Type)
    (region : E)
    (affectedByHumanUse withinPurification : E → Prop)
    (beyond : ¬ affectedByHumanUse region)
    (scope : ∀ x, withinPurification x → affectedByHumanUse x)
    : ¬ withinPurification region := fun h => beyond (scope region h)

/-- ST Suppl. 74.7. Ordering the effects of the conflagration. -/
theorem a_single_conflagration_can_have_effects_on_both_sides_of_judgment
    (E : Type)
    (preliminary subsequent : E)
    (occursBeforeJudgment occursAfterJudgment belongsToConflagration : E → Prop)
    (first : belongsToConflagration preliminary ∧ occursBeforeJudgment preliminary)
    (second : belongsToConflagration subsequent ∧ occursAfterJudgment subsequent)
    : (∃ x, belongsToConflagration x ∧ occursBeforeJudgment x) ∧ (∃ x, belongsToConflagration x ∧ occursAfterJudgment x) := ⟨⟨preliminary, first⟩, ⟨subsequent, second⟩⟩

/-- ST Suppl. 74.8. Different effects on different subjects. -/
theorem impassibility_limits_the_later_punitive_action
    (E : Type)
    (blessed : E)
    (impassible suffersFire : E → Prop)
    (glory : impassible blessed)
    (suffering : ∀ x, suffersFire x → ¬ impassible x)
    : ¬ suffersFire blessed := fun h => suffering blessed h glory

/-- ST Suppl. 74.9. Brightness and burning. -/
theorem the_interpretation_distributes_different_aspects_of_fire_to_different_ends
    (E : Type)
    (brightness burning : E)
    (servesGlory servesPunishment : E → Prop)
    (light : servesGlory brightness)
    (penalty : servesPunishment burning)
    : (∃ x, servesGlory x) ∧ (∃ x, servesPunishment x) := ⟨⟨brightness, light⟩, ⟨burning, penalty⟩⟩

/-- ST Suppl. 75.1. Why a separated soul cannot be the whole human being. -/
theorem the_final_good_of_the_whole_person_requires_an_embodied_subject
    (E : Type)
    (human : E)
    (reachesFinalGood embodiedAtFulfillment willRise : E → Prop)
    (endAttained : reachesFinalGood human)
    (hylomorphism : ∀ x, reachesFinalGood x → embodiedAtFulfillment x)
    (afterDeath : ∀ x, embodiedAtFulfillment x → willRise x)
    : willRise human := afterDeath human (hylomorphism human endAttained)

/-- ST Suppl. 75.2. Resurrection and a common human nature. -/
theorem a_species_wide_need_for_embodiment_gives_a_universal_conclusion
    (E : Type)
    (humanSoul foreverSeparate finalStateFitting : E → Prop)
    (completion : ∀ x, humanSoul x → finalStateFitting x)
    (nature : ∀ x, humanSoul x → foreverSeparate x → ¬ finalStateFitting x)
    : ∀ x, humanSoul x → ¬ foreverSeparate x := fun x h s => nature x h s (completion x h)

/-- ST Suppl. 75.3. Natural desire and supernatural efficiency. -/
theorem an_inclination_toward_union_need_not_supply_an_active_principle_of_resurrection
    (E : Type)
    (resurrection : E)
    (naturalInclination naturalActivePrinciple naturalWithoutQualification : E → Prop)
    (tendency : naturalInclination resurrection)
    (power : ¬ naturalActivePrinciple resurrection)
    (definition : ∀ x, naturalWithoutQualification x → naturalActivePrinciple x)
    : naturalInclination resurrection ∧ ¬ naturalWithoutQualification resurrection := ⟨tendency, fun h => power (definition resurrection h)⟩

/-- ST Suppl. 76.1. The resurrection of Christ as instrumental cause. -/
theorem christian_mediation_connects_the_principal_and_instrumental_causes
    (E : Type)
    (divine christ ourRising : E)
    (actsThrough instrumentalFor : E → E → Prop)
    (union : actsThrough divine christ)
    (resurrection : instrumentalFor christ ourRising)
    : ∃ mediator, actsThrough divine mediator ∧ instrumentalFor mediator ourRising := ⟨christ, union, resurrection⟩

/-- ST Suppl. 76.2. What the trumpet signifies. -/
theorem the_image_of_the_trumpet_brings_together_a_call_and_an_assembly
    (E : Type)
    (summons : E)
    (signalsGathering directsToJudgment trumpetImage : E → Prop)
    (assembly : signalsGathering summons)
    (purpose : directsToJudgment summons)
    (analogy : ∀ x, signalsGathering x → directsToJudgment x → trumpetImage x)
    : trumpetImage summons := analogy summons assembly purpose

/-- ST Suppl. 76.3. The scope of angelic ministry. -/
theorem preparation_of_matter_and_the_restoration_of_life_have_different_agents
    (E : Type)
    (angel god : E)
    (gathersMatter givesLife : E → Prop)
    (ministry : gathersMatter angel)
    (limit : ¬ givesLife angel)
    (divinity : givesLife god)
    : (∃ x, gathersMatter x ∧ ¬ givesLife x) ∧ (∃ x, givesLife x) := ⟨⟨angel, ministry, limit⟩, ⟨god, divinity⟩⟩

/-- ST Suppl. 77.1. Resurrection and the end of celestial motion. -/
theorem a_cosmic_cycle_cannot_by_itself_fix_the_time_of_supernatural_resurrection
    (E : Type)
    (rising : E)
    (causedByHeaven periodicByHeaven : E → Prop)
    (supernatural : ¬ causedByHeaven rising)
    (periodicity : ∀ x, periodicByHeaven x → causedByHeaven x)
    : ¬ periodicByHeaven rising := fun h => supernatural (periodicity rising h)

/-- ST Suppl. 77.2. The date is withheld. -/
theorem a_hidden_terminal_time_cannot_be_computed_from_a_known_beginning_alone
    (E : Type)
    (beginning ending : E)
    (knownDate : E → Prop)
    (start : knownDate beginning)
    (hiddenEnd : ¬ knownDate ending)
    : ¬ (∀ x y, knownDate x → knownDate y) := fun h => hiddenEnd (h beginning ending start)

/-- ST Suppl. 77.3. A conjecture about the hour. -/
theorem a_conjectured_hour_does_not_supply_a_certain_hour
    (E : Type)
    (hour : E)
    (conjectured established : E → Prop)
    (proposal : conjectured hour)
    (uncertain : ¬ established hour)
    : ¬ (∀ x, conjectured x → established x) := fun h => uncertain (h hour proposal)

/-- ST Suppl. 77.4. Time occupied by preparation. -/
theorem a_successive_preparation_can_terminate_in_an_instantaneous_completion
    (E : Type)
    (gathering vivification : E)
    (successive instantaneous endsIn : E → Prop)
    (ministry : successive gathering)
    (divineAct : instantaneous vivification)
    (completion : endsIn vivification)
    : (∃ x, successive x) ∧ (∃ y, instantaneous y ∧ endsIn y) := ⟨⟨gathering, ministry⟩, ⟨vivification, divineAct, completion⟩⟩

/-- ST Suppl. 78.1. Those living at the last judgment. -/
theorem leaving_the_present_form_of_life_applies_to_those_alive_at_the_end
    (E : Type)
    (survivor : E)
    (nowInMortalLife hasFutureLife crossesDeath : E → Prop)
    (present : nowInMortalLife survivor)
    (future : hasFutureLife survivor)
    (departure : ∀ x, nowInMortalLife x → hasFutureLife x → crossesDeath x)
    : crossesDeath survivor := departure survivor present future

/-- ST Suppl. 78.2. Resolution into the elements. -/
theorem the_renewed_body_presupposes_a_resolution_of_the_old_mixture_in_this_account
    (E : Type)
    (body : E)
    (oldMixture heavenlyMotionCeased resolves : E → Prop)
    (constitution : oldMixture body)
    (endOfMotion : heavenlyMotionCeased body)
    (physics : ∀ x, oldMixture x → heavenlyMotionCeased x → resolves x)
    : resolves body := physics body constitution endOfMotion

/-- ST Suppl. 78.3. The relation of the ashes to the soul. -/
theorem divine_appointment_can_determine_reunion_without_a_special_natural_power_in_ashes
    (E : Type)
    (ashes : E)
    (appointedForReunion possessesSeminalForce : E → Prop)
    (providence : appointedForReunion ashes)
    (physics : ¬ possessesSeminalForce ashes)
    : ¬ (∀ x, appointedForReunion x → possessesSeminalForce x) := fun h => physics (h ashes providence)

/-- ST Suppl. 79.1. The bodily subject of resurrection. -/
theorem rising_again_requires_the_return_of_the_body_that_fell
    (E : Type)
    (fallen raised : E)
    (countsAsResurrection : E → Prop)
    (identityCriterion : ∀ x, countsAsResurrection x → x = fallen)
    (restoration : countsAsResurrection raised)
    : raised = fallen := identityCriterion raised restoration

/-- ST Suppl. 79.2. Numerical identity of the person. -/
theorem the_one_who_receives_the_final_good_must_be_the_one_whose_end_it_is
    (E : Type)
    (living restored : E)
    (reachesEndOf : E → E → Prop)
    (completion : reachesEndOf restored living)
    (identity : ∀ x y, reachesEndOf x y → x = y)
    : restored = living := identity restored living completion

/-- ST Suppl. 79.3. Arrangement of bodily parts. -/
theorem personal_identity_and_the_actual_arrangement_of_parts_are_distinct_questions
    (E : Type)
    (rearranged : E)
    (samePerson sameAccidentalArrangement : E → Prop)
    (identity : samePerson rearranged)
    (possibleVariation : ¬ sameAccidentalArrangement rearranged)
    : ¬ (∀ x, samePerson x → sameAccidentalArrangement x) := fun h => possibleVariation (h rearranged identity)

end Aquinas.Supplement
