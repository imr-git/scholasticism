import Scholasticism.Aquinas.SupplementContritionEfficacy

namespace Aquinas.Supplement

/-- ST Suppl. 6.1. A sufficient cause and its conditions (objection 1). -/
theorem grace_as_sufficient_cause_would_exclude_confession_only_if_grace_were_available_independently_of_it
    (E : Type)
    (forgiven : E)
    (receivesGrace receivesOrDesiresConfession : E → Prop)
    (grace : receivesGrace forgiven)
    (independence : ¬ receivesOrDesiresConfession forgiven)
    : ¬ (∀ x, receivesGrace x → receivesOrDesiresConfession x) := fun h => independence (h forgiven grace)

/-- ST Suppl. 6.1. Peter, Mary Magdalene and Paul (objection 2). -/
theorem an_argument_from_silence_requires_completeness_of_the_record
    (E : Type)
    (peter : E)
    (confessionRecorded confessed : E → Prop)
    (silence : ¬ confessionRecorded peter)
    (completeness : ∀ x, confessed x → confessionRecorded x)
    : ¬ confessed peter := fun h => silence (completeness peter h)

/-- ST Suppl. 6.1. The responsible person and the source of a remedy (objection 3). -/
theorem an_external_remedy_for_inherited_fault_does_not_formally_imply_an_exclusively_internal_remedy_for_personal_fault
    (E : Type)
    (actual : E)
    (personallyCaused needsCooperation needsExternalHelp : E → Prop)
    (ownAct : personallyCaused actual)
    (cooperation : ∀ x, personallyCaused x → needsCooperation x)
    (proposedExclusivity : ∀ x, needsCooperation x → ¬ needsExternalHelp x)
    : ¬ needsExternalHelp actual := proposedExclusivity actual (cooperation actual ownAct)

/-- ST Suppl. 6.1. An independently chosen penalty (objection 4). -/
theorem a_self_imposed_penalty_can_match_the_magnitude_of_a_judicial_penalty_without_its_institutional_source
    (ownPenalty imposedPenalty : Nat)
    (severity : imposedPenalty ≤ ownPenalty)
    : ¬ ownPenalty < imposedPenalty := Nat.not_lt_of_ge severity

/-- ST Suppl. 6.1. The physician’s need to know (contrary argument 1). -/
theorem the_need_for_a_remedy_through_another_can_imply_the_need_to_disclose_the_illness
    (E : Type)
    (person : E)
    (needsRemedy reliesOnPhysician mustDisclose : E → Prop)
    (need : needsRemedy person)
    (externalCare : ∀ x, needsRemedy x → reliesOnPhysician x)
    (boethianComparison : ∀ x, reliesOnPhysician x → mustDisclose x)
    : mustDisclose person := boethianComparison person (externalCare person need)

/-- ST Suppl. 6.1. The penitent as accused (contrary argument 2). -/
theorem separating_judge_and_defendant_creates_a_need_for_the_other_judges_knowledge
    (E : Type)
    (accused judge : E)
    (judges obtainsDisclosure : E → E → Prop)
    (jurisdiction : judges judge accused)
    (distinction : judge ≠ accused)
    (hearing : ∀ x y, judges x y → x ≠ y → obtainsDisclosure x y)
    : ∃ x, x ≠ accused ∧ obtainsDisclosure x accused := ⟨judge, distinction, hearing judge accused jurisdiction distinction⟩

/-- ST Suppl. 6.1. Grace, sacramental purpose and temporal debt (reply 1). -/
theorem graces_sufficiency_for_pardon_is_compatible_with_an_actual_or_intended_sacramental_condition
    (E : Type)
    (penitent : E)
    (hasGrace forgiven actualConfession intendsConfession : E → Prop)
    (grace : hasGrace penitent)
    (sufficiency : ∀ x, hasGrace x → forgiven x)
    (sacramentalOrder : ∀ x, hasGrace x → actualConfession x ∨ intendsConfession x)
    : forgiven penitent ∧ (actualConfession penitent ∨ intendsConfession penitent) := ⟨sufficiency penitent grace, sacramentalOrder penitent grace⟩

/-- ST Suppl. 6.1. Two answers to the narrative examples (reply 2). -/
theorem a_missing_report_is_compatible_with_an_occurrence_and_christs_extraordinary_power_supplies_a_second_answer
    (E : Type)
    (caseA caseB : E)
    (recorded occurred receivedDirectly : E → Prop)
    (silence : ¬ recorded caseA)
    (occurrence : occurred caseA)
    (excellence : receivedDirectly caseB)
    : (∃ x, occurred x ∧ ¬ recorded x) ∧ (∃ y, receivedDirectly y) := ⟨⟨caseA, occurrence, silence⟩, ⟨caseB, excellence⟩⟩

/-- ST Suppl. 6.1. Cooperation and insufficiency (reply 3). -/
theorem personal_cooperation_with_a_remedy_does_not_imply_independent_sufficiency
    (E : Type)
    (actual : E)
    (needsOwnCooperation beyondUnaidedPower externallyAssisted : E → Prop)
    (freeAct : needsOwnCooperation actual)
    (aversion : beyondUnaidedPower actual)
    (aid : ∀ x, beyondUnaidedPower x → externallyAssisted x)
    : needsOwnCooperation actual ∧ externallyAssisted actual := ⟨freeAct, aid actual aversion⟩

/-- ST Suppl. 6.1. The source of satisfaction’s power (reply 4). -/
theorem sacramental_satisfaction_requires_more_than_the_numerical_measure_of_a_chosen_penalty
    (E : Type)
    (selfChosen : E)
    (sufficientInMagnitude imposedThroughKeys sacramentalSatisfaction : E → Prop)
    (quantity : sufficientInMagnitude selfChosen)
    (privateChoice : ¬ imposedThroughKeys selfChosen)
    (order : ∀ x, sacramentalSatisfaction x → imposedThroughKeys x)
    : sufficientInMagnitude selfChosen ∧ ¬ sacramentalSatisfaction selfChosen := ⟨quantity, fun h => privateChoice (order selfChosen h)⟩

/-- ST Suppl. 6.2. Adam and Cain (objection 1). -/
theorem a_rebuke_under_natural_law_would_establish_the_natural_obligation_of_the_precise_act_omitted
    (E : Type)
    (confession : E)
    (rebukedForOmitting naturalPrecept : E → Prop)
    (genesisReading : rebukedForOmitting confession)
    (onlyNaturalLaw : ∀ x, rebukedForOmitting x → naturalPrecept x)
    : naturalPrecept confession := onlyNaturalLaw confession genesisReading

/-- ST Suppl. 6.2. Isaiah and the two laws (objection 2). -/
theorem a_practice_found_under_both_laws_would_be_natural_if_continuity_of_name_guaranteed_continuity_of_precept
    (E : Type)
    (practice : E)
    (inOldLaw inNewLaw naturalPrecept : E → Prop)
    (isaiah : inOldLaw practice)
    (church : inNewLaw practice)
    (proposedCriterion : ∀ x, inOldLaw x → inNewLaw x → naturalPrecept x)
    : naturalPrecept practice := proposedCriterion practice isaiah church

/-- ST Suppl. 6.2. Job’s acknowledgment (objection 3). -/
theorem the_inference_from_jobs_conduct_needs_a_normative_reading_of_that_conduct
    (E : Type)
    (jobsAcknowledgment : E)
    (observedUnderNaturalLaw commandedByNaturalLaw : E → Prop)
    (record : observedUnderNaturalLaw jobsAcknowledgment)
    (proposedNorm : ∀ x, observedUnderNaturalLaw x → commandedByNaturalLaw x)
    : commandedByNaturalLaw jobsAcknowledgment := proposedNorm jobsAcknowledgment record

/-- ST Suppl. 6.2. Isidore’s test of commonality (contrary argument 1). -/
theorem a_mode_varying_across_communities_fails_the_universality_criterion_invoked_for_natural_law
    (E F : Type)
    (first second : E)
    (modeOfConfession : E → F)
    (wouldBeNatural : Prop)
    (difference : modeOfConfession first ≠ modeOfConfession second)
    (isidore : wouldBeNatural → ∀ x y, modeOfConfession x = modeOfConfession y)
    : ¬ wouldBeNatural := fun h => difference (isidore h first second)

/-- ST Suppl. 6.2. The office of the keys (contrary argument 2). -/
theorem the_specific_rite_depends_on_an_office_beyond_the_institution_of_natural_law
    (E : Type)
    (ecclesialKeys : E)
    (naturallyInstituted : E → Prop)
    (riteNatural : Prop)
    (keys : ¬ naturallyInstituted ecclesialKeys)
    (dependency : riteNatural → naturallyInstituted ecclesialKeys)
    : ¬ riteNatural := fun h => keys (dependency h)

/-- ST Suppl. 6.2. Two readings of the rebukes (reply 1). -/
theorem natural_requirements_of_acknowledgment_and_truthfulness_do_not_fix_a_voluntary_sacramental_rite
    (E : Type)
    (recognition truthfulAnswer sacramentalDisclosure : E)
    (naturallyRequired : E → Prop)
    (beforeGod : naturallyRequired recognition)
    (questionedByJudge : naturallyRequired truthfulAnswer)
    (specifiedRite : ¬ naturallyRequired sacramentalDisclosure)
    : recognition ≠ sacramentalDisclosure ∧ truthfulAnswer ≠ sacramentalDisclosure := ⟨fun h => specifiedRite (h ▸ beforeGod), fun h => specifiedRite (h ▸ questionedByJudge)⟩

/-- ST Suppl. 6.2. Continuity of acknowledgment and change of form (reply 2). -/
theorem a_sacrificial_disclosure_need_not_specify_the_particular_fault_as_later_confession_does
    (E : Type)
    (mosaicOffering newConfession : E)
    (outwardlyShowsFault specifiesCircumstances : E → Prop)
    (oldSign : outwardlyShowsFault mosaicOffering)
    (newSign : outwardlyShowsFault newConfession)
    (oldLimit : ¬ specifiesCircumstances mosaicOffering)
    (newForm : specifiesCircumstances newConfession)
    : (outwardlyShowsFault mosaicOffering ∧ outwardlyShowsFault newConfession) ∧ mosaicOffering ≠ newConfession := ⟨⟨oldSign, newSign⟩, fun h => oldLimit (h ▸ newForm)⟩

/-- ST Suppl. 6.2. Job’s words under the gloss (reply 3). -/
theorem refusing_to_deny_a_detected_fault_is_a_more_specific_reading_of_jobs_statement
    (E : Type)
    (response : E)
    (detectedFault refusesDenial voluntarySacramentalDisclosure : E → Prop)
    (detected : detectedFault response)
    (truthful : refusesDenial response)
    (distinctSituation : ¬ voluntarySacramentalDisclosure response)
    : ∃ x, detectedFault x ∧ refusesDenial x ∧ ¬ voluntarySacramentalDisclosure x := ⟨response, detected, truthful, distinctSituation⟩

/-- ST Suppl. 6.3. The second plank (objection 1). -/
theorem absence_of_mortal_shipwreck_excludes_the_remedy_only_if_it_has_no_other_object
    (E : Type)
    (person : E)
    (sufferedShipwreck needsPenance owesConfession : E → Prop)
    (intact : ¬ sufferedShipwreck person)
    (narrowRemedy : ∀ x, needsPenance x → sufferedShipwreck x)
    (partOfRemedy : ∀ x, owesConfession x → needsPenance x)
    : ¬ owesConfession person := fun h => intact (narrowRemedy person (partOfRemedy person h))

/-- ST Suppl. 6.3. A ruler without a human superior (objection 2). -/
theorem absence_of_a_superior_in_one_forum_would_exclude_confession_only_if_that_were_the_relevant_forum
    (E : Type)
    (prelate : E)
    (worldlySuperior confessesToAnother : E → Prop)
    (highestOffice : ¬ worldlySuperior prelate)
    (forumIdentification : ∀ x, confessesToAnother x → worldlySuperior x)
    : ¬ confessesToAnother prelate := fun h => highestOffice (forumIdentification prelate h)

/-- ST Suppl. 6.3. The case of venial sins alone (objection 3). -/
theorem absence_of_mortal_sin_excludes_the_specific_medicinal_obligation_defined_by_mortal_sin
    (E : Type)
    (penitent : E)
    (mortalFault medicinallyBound : E → Prop)
    (venialOnly : ¬ mortalFault penitent)
    (scope : ∀ x, medicinallyBound x → mortalFault x)
    : ¬ medicinallyBound penitent := fun h => venialOnly (scope penitent h)

/-- ST Suppl. 6.3. The obligations of coordinate parts (contrary argument 1). -/
theorem an_argument_from_coordinate_parts_needs_a_common_rule_of_obligation
    (E : Type)
    (person : E)
    (owesContrition owesSatisfaction owesConfession : E → Prop)
    (contrition : owesContrition person)
    (satisfaction : owesSatisfaction person)
    (commonOrder : ∀ x, owesContrition x → owesSatisfaction x → owesConfession x)
    : owesConfession person := commonOrder person contrition satisfaction

/-- ST Suppl. 6.3. The decree’s age qualification (contrary argument 2). -/
theorem the_decretals_rule_applies_to_each_person_who_has_reached_the_age_of_discretion
    (E : Type)
    (person : E)
    (reachedDiscretion underConfessionPrecept : E → Prop)
    (age : reachedDiscretion person)
    (canon : ∀ x, reachedDiscretion x → underConfessionPrecept x)
    : underConfessionPrecept person := canon person age

/-- ST Suppl. 6.3. The lesser fault before shipwreck (reply 1). -/
theorem avoiding_mortal_shipwreck_does_not_excise_the_penitential_relevance_of_a_venial_fault
    (E : Type)
    (person : E)
    (shipwreck venialFault scopeForPenance : E → Prop)
    (integrity : ¬ shipwreck person)
    (lesserFault : venialFault person)
    (remedy : ∀ x, venialFault x → scopeForPenance x)
    : ¬ shipwreck person ∧ scopeForPenance person := ⟨integrity, remedy person lesserFault⟩

/-- ST Suppl. 6.3. Office and ministerial jurisdiction (reply 2). -/
theorem two_orders_of_authority_can_place_the_penitent_and_the_confessor_in_opposite_relations
    (E : Type)
    (prelate confessor : E)
    (aboveInOffice judgesAsMinister : E → E → Prop)
    (rank : aboveInOffice prelate confessor)
    (christsVicar : judgesAsMinister confessor prelate)
    : ∃ x y, aboveInOffice x y ∧ judgesAsMinister y x := ⟨prelate, confessor, rank, christsVicar⟩

/-- ST Suppl. 6.3. Two interpretations where no mortal fault is known (reply 3). -/
theorem two_readings_of_the_decree_can_agree_on_presentation_while_differing_on_venial_confession
    (E : Type)
    (broad narrow : E)
    (requiresPresentation requiresVenialConfession : E → Prop)
    (commonA : requiresPresentation broad)
    (commonB : requiresPresentation narrow)
    (firstReading : requiresVenialConfession broad)
    (secondReading : ¬ requiresVenialConfession narrow)
    : (requiresPresentation broad ∧ requiresPresentation narrow) ∧ broad ≠ narrow := ⟨⟨commonA, commonB⟩, fun h => secondReading (h ▸ firstReading)⟩

end Aquinas.Supplement
