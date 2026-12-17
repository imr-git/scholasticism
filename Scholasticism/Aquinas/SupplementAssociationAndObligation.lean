import Scholasticism.Aquinas.SupplementSubjectAndCauseOfCensure

namespace Aquinas.Supplement

/-- ST Suppl. 23.1. The spiritual end and bodily acts (objection 1). -/
theorem a_spiritual_jurisdiction_would_exclude_bodily_acts_only_if_its_scope_omitted_every_bodily_means
    (E : Type)
    (encounter : E)
    (bodily withinScope prohibitionApplies : E → Prop)
    (materialDescription : bodily encounter)
    (exclusiveDomain : ∀ x, bodily x → ¬ withinScope x)
    (jurisdictionRule : ∀ x, prohibitionApplies x → withinScope x)
    : ¬ prohibitionApplies encounter := fun h => exclusiveDomain encounter materialDescription (jurisdictionRule encounter h)

/-- ST Suppl. 23.1. The obligation to help an enemy (objection 2). -/
theorem a_required_act_of_charitable_aid_supplies_a_permitted_case_of_contact
    (E : Type)
    (aid : E)
    (urgentNeed owesAid permittedContact : E → Prop)
    (danger : urgentNeed aid)
    (charity : ∀ x, urgentNeed x → owesAid x)
    (consistency : ∀ x, owesAid x → permittedContact x)
    : ∃ x, permittedContact x := ⟨aid, a_requirement_of_charity_can_supply_an_exception_for_necessary_aid E aid urgentNeed owesAid permittedContact danger charity consistency⟩

/-- ST Suppl. 23.1. Sharing a meal (contrary argument 1). -/
theorem pauls_table_restriction_supplies_an_example_against_blanket_permission_for_all_bodily_encounters
    (E : Type)
    (sharedMeal : E)
    (bodily permitted : E → Prop)
    (meal : bodily sharedMeal)
    (paul : ¬ permitted sharedMeal)
    : ¬ (∀ x, bodily x → permitted x) := fun h => paul (h sharedMeal meal)

/-- ST Suppl. 23.1. An art governing its means (reply 1). -/
theorem authority_over_an_end_can_reach_a_bodily_means_to_that_end
    (E : Type)
    (bodilyAct spiritualEnd : E)
    (orderedTo : E → E → Prop)
    (underAuthority : E → Prop)
    (ordination : orderedTo bodilyAct spiritualEnd)
    (endJurisdiction : underAuthority spiritualEnd)
    (means : ∀ x y, orderedTo x y → underAuthority y → underAuthority x)
    : underAuthority bodilyAct := means bodilyAct spiritualEnd ordination endJurisdiction

/-- ST Suppl. 23.1. The limits imposed by charity itself (reply 2). -/
theorem an_exception_for_charity_rejects_forbidding_the_contact_in_a_case_requiring_it
    (E : Type)
    (caseOfNeed : E)
    (owedByCharity contactForbidden : E → Prop)
    (duty : owedByCharity caseOfNeed)
    (exceptionRule : ∀ x, owedByCharity x → ¬ contactForbidden x)
    : ¬ contactForbidden caseOfNeed := exceptionRule caseOfNeed duty

/-- ST Suppl. 23.2. A defective comparison of distance (objection 1). -/
theorem the_analogy_with_a_person_outside_baptism_depends_on_distance_alone_governing_the_legal_effect_of_contact
    (E : Type)
    (unbaptized censured : E)
    (distance : E → Nat)
    (contactPenalized : E → Prop)
    (further : distance censured ≤ distance unbaptized)
    (noPenalty : ¬ contactPenalized unbaptized)
    (monotonicity : ∀ x y, distance x ≤ distance y → contactPenalized x → contactPenalized y)
    : ¬ contactPenalized censured := fun h => noPenalty (monotonicity censured unbaptized further h)

/-- ST Suppl. 23.2. The threatened regress (objection 2). -/
theorem a_uniform_contact_rule_would_propagate_a_censure_through_two_successive_associations
    (E : Type)
    (first second third : E)
    (communicatesWith : E → E → Prop)
    (censured : E → Prop)
    (start : censured first)
    (chain : communicatesWith second first ∧ communicatesWith third second)
    (uniform : ∀ x y, communicatesWith x y → censured y → censured x)
    : censured third := uniform third second chain.2 (uniform second first chain.1 start)

/-- ST Suppl. 23.2. Participation and one’s own communion (contrary argument 1). -/
theorem a_prohibited_contact_reaches_the_participants_own_standing_under_the_contrarys_departure_rule
    (E : Type)
    (participant : E)
    (breaksDisciplinaryCommunion incursCensure : E → Prop)
    (departure : breaksDisciplinaryCommunion participant)
    (consequence : ∀ x, breaksDisciplinaryCommunion x → incursCensure x)
    : incursCensure participant := consequence participant departure

/-- ST Suppl. 23.2. The persons whom the discipline aims to correct (reply 1). -/
theorem a_rule_for_the_correction_of_subjects_need_not_extend_to_persons_outside_that_care
    (E : Type)
    (subject outsider : E)
    (underCorrectiveCare contactRestricted : E → Prop)
    (scope : underCorrectiveCare subject ∧ ¬ underCorrectiveCare outsider)
    (caseOfDiscipline : contactRestricted subject)
    (operativeScope : ∀ x, contactRestricted x → underCorrectiveCare x)
    : contactRestricted subject ∧ ¬ contactRestricted outsider := ⟨caseOfDiscipline, fun h => scope.2 (operativeScope outsider h)⟩

/-- ST Suppl. 23.2. Why the third person is outside the chain (reply 2). -/
theorem a_lesser_censure_on_the_second_person_stops_the_automatic_chain_to_a_third
    (E : Type)
    (second third : E)
    (minor : E → Prop)
    (ordinaryContact canIncurThrough : E → E → Prop)
    (secondaryStatus : minor second)
    (encounter : ordinaryContact third second)
    (exceptionRule : ∀ x y, ordinaryContact x y → minor y → ¬ canIncurThrough x y)
    : ¬ canIncurThrough third second := exceptionRule third second encounter secondaryStatus

/-- ST Suppl. 23.3. The scope of the decretal (objection 1). -/
theorem the_argument_from_facing_death_to_mortal_guilt_requires_the_prohibition_to_be_exclusive_to_mortal_fault
    (E : Type)
    (encounter : E)
    (shouldAvoidEvenInDanger mortal : E → Prop)
    (decretal : shouldAvoidEvenInDanger encounter)
    (exclusivity : ∀ x, shouldAvoidEvenInDanger x → mortal x)
    : mortal encounter := exclusivity encounter decretal

/-- ST Suppl. 23.3. What the precept directly commands (objection 2). -/
theorem the_general_rule_for_breaching_a_precept_entails_mortal_guilt_only_after_classifying_the_contact_as_a_direct_breach
    (E : Type)
    (meeting : E)
    (directlyContraryToPrecept mortal : E → Prop)
    (classification : directlyContraryToPrecept meeting)
    (bindingRule : ∀ x, directlyContraryToPrecept x → mortal x)
    : mortal meeting := bindingRule meeting classification

/-- ST Suppl. 23.3. The inference from nonadmission (objection 3). -/
theorem exclusion_from_the_eucharist_would_imply_mortal_fault_only_if_every_exclusion_required_personal_fault
    (E : Type)
    (person : E)
    (excludedFromEucharist personallyMortallyGuilty : E → Prop)
    (minorCensure : excludedFromEucharist person)
    (proposedCondition : ∀ x, excludedFromEucharist x → personallyMortallyGuilty x)
    : personallyMortallyGuilty person := proposedCondition person minorCensure

/-- ST Suppl. 23.3. A case deserving major censure (objection 4). -/
theorem liability_to_major_censure_for_a_case_of_contact_does_not_classify_every_contact_as_mortal
    (E : Type)
    (grave light : E)
    (contact mortal : E → Prop)
    (first : contact grave ∧ mortal grave)
    (second : contact light ∧ ¬ mortal light)
    : (∃ x, contact x ∧ mortal x) ∧ ¬ (∀ x, contact x → mortal x) := ⟨⟨grave, first⟩, fun h => second.2 (h light second.1)⟩

/-- ST Suppl. 23.3. Who may give absolution in the ordinary case (contrary argument 1). -/
theorem absolution_by_an_unassigned_priest_would_be_an_exception_to_a_rule_requiring_jurisdiction_for_every_mortal_case
    (E : Type)
    (encounter : E)
    (absolvedWithoutSpecialJurisdiction mortal : E → Prop)
    (ordinaryPractice : absolvedWithoutSpecialJurisdiction encounter)
    (condition : ∀ x, mortal x → ¬ absolvedWithoutSpecialJurisdiction x)
    : ¬ mortal encounter := fun h => condition encounter h ordinaryPractice

/-- ST Suppl. 23.3. The measure imposed by custom (contrary argument 2). -/
theorem the_customary_measure_of_penance_counters_the_universal_claim_if_it_is_not_the_measure_required_for_mortal_fault
    (E : Type)
    (encounter : E)
    (hasMortalMeasure mortal : E → Prop)
    (custom : ¬ hasMortalMeasure encounter)
    (proportionality : ∀ x, mortal x → hasMortalMeasure x)
    : ¬ mortal encounter := fun h => custom (proportionality encounter h)

/-- ST Suppl. 23.3. Two interpretations of the decretal (reply 1). -/
theorem a_rule_of_moral_avoidance_shared_by_two_grades_does_not_identify_the_grade_of_an_act
    (E : Type)
    (venialAct : E)
    (avoid mortal : E → Prop)
    (avoidance : avoid venialAct)
    (lowerGrade : ¬ mortal venialAct)
    : ¬ (∀ x, avoid x → mortal x) := fun h => lowerGrade (h venialAct avoidance)

/-- ST Suppl. 23.3. The direct and consequential objects of the precept (reply 2). -/
theorem direct_participation_in_worship_and_ordinary_contact_can_have_different_moral_grades_under_the_precept
    (E : Type)
    (worship ordinary : E)
    (directlyViolates mortal : E → Prop)
    (direct : directlyViolates worship)
    (directGravity : ∀ x, directlyViolates x → mortal x)
    (limitedCase : ¬ mortal ordinary)
    : mortal worship ∧ ¬ mortal ordinary := ⟨directGravity worship direct, limitedCase⟩

/-- ST Suppl. 23.3. A common interdict as a counterexample (reply 3). -/
theorem a_person_without_personal_guilt_who_is_affected_by_an_interdict_refutes_the_inference_from_exclusion_to_guilt
    (E : Type)
    (person : E)
    (barredFromCommunion personallyGuilty : E → Prop)
    (interdict : barredFromCommunion person)
    (innocent : ¬ personallyGuilty person)
    : ¬ (∀ x, barredFromCommunion x → personallyGuilty x) := fun h => innocent (h person interdict)

/-- ST Suppl. 23.3. Persistence in defiance (reply 4). -/
theorem pertinacity_can_add_a_grave_feature_absent_from_a_single_light_contact
    (E : Type)
    (isolated persistent : E)
    (contact contempt mortal : E → Prop)
    (single : contact isolated ∧ ¬ mortal isolated)
    (obstinateCase : contact persistent ∧ contempt persistent)
    (gravity : ∀ x, contact x → contempt x → mortal x)
    : mortal persistent ∧ ¬ mortal isolated := ⟨gravity persistent obstinateCase.1 obstinateCase.2, single.2⟩

end Aquinas.Supplement
