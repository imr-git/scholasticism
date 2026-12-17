import Scholasticism.Aquinas.SupplementConfessionIntegrity

namespace Aquinas.Supplement

/-- ST Suppl. 9.3. A messenger or a letter (objection 1). -/
theorem transmission_of_information_would_suffice_if_manifestation_were_the_sole_condition
    (E : Type)
    (writing : E)
    (conveysConscience adequateSacramentalMode : E → Prop)
    (message : conveysConscience writing)
    (proposedCriterion : ∀ m, conveysConscience m → adequateSacramentalMode m)
    : adequateSacramentalMode writing := proposedCriterion writing message

/-- ST Suppl. 9.3. A difference of language (objection 2). -/
theorem a_case_requiring_an_interpreter_defeats_an_unconditional_personal_voice_requirement
    (E : Type)
    (foreignSpeaker : E)
    (canBeUnderstoodUnaided canDiscloseThroughInterpreter : E → Prop)
    (languageBarrier : ¬ canBeUnderstoodUnaided foreignSpeaker)
    (translation : canDiscloseThroughInterpreter foreignSpeaker)
    : ¬ (∀ x, canDiscloseThroughInterpreter x → canBeUnderstoodUnaided x) := fun h => languageBarrier (h foreignSpeaker translation)

/-- ST Suppl. 9.3. A letter to an absent confessor (objection 3). -/
theorem absence_of_the_ordinary_priest_would_make_writing_necessary_only_if_that_addressee_had_absolute_priority
    (E : Type)
    (caseOfAbsence : E)
    (ordinaryAbsent canWrite mustWrite : E → Prop)
    (absence : ordinaryAbsent caseOfAbsence)
    (feasible : canWrite caseOfAbsence)
    (priority : ∀ x, ordinaryAbsent x → canWrite x → mustWrite x)
    : mustWrite caseOfAbsence := priority caseOfAbsence absence feasible

/-- ST Suppl. 9.3. Confession by the mouth (contrary argument 1). -/
theorem an_analogy_with_oral_profession_of_faith_needs_a_common_rule_for_the_normal_mode
    (E : Type)
    (faith penance : E)
    (usualOralMode : E → Prop)
    (romans : usualOralMode faith)
    (analogousDuty : usualOralMode faith → usualOralMode penance)
    : usualOralMode penance := analogousDuty romans

/-- ST Suppl. 9.3. The one who acted personally (contrary argument 2). -/
theorem a_personal_penitential_act_corresponds_to_the_personal_agency_of_the_prior_fault
    (E F : Type)
    (penitent : E)
    (fault : F)
    (personallyCommitted mustPersonallyRepent shouldPersonallyConfess : E → F → Prop)
    (deed : personallyCommitted penitent fault)
    (reparation : ∀ x y, personallyCommitted x y → mustPersonallyRepent x y)
    (partRule : ∀ x y, mustPersonallyRepent x y → shouldPersonallyConfess x y)
    : shouldPersonallyConfess penitent fault := partRule penitent fault (reparation penitent fault deed)

/-- ST Suppl. 9.3. The mode appointed for a sacrament (reply 1). -/
theorem enough_to_communicate_is_a_weaker_condition_than_enough_to_fulfil_the_appointed_sign
    (E : Type)
    (substitute : E)
    (communicates hasAppointedForm adequateAsRite : E → Prop)
    (meaning : communicates substitute)
    (missingForm : ¬ hasAppointedForm substitute)
    (sign : ∀ x, adequateAsRite x → hasAppointedForm x)
    : communicates substitute ∧ ¬ adequateAsRite substitute := ⟨meaning, fun h => missingForm (sign substitute h)⟩

/-- ST Suppl. 9.3. Writing, gesture or interpretation (reply 2). -/
theorem an_alternative_mode_can_satisfy_a_personal_obligation_when_unaided_speech_is_impossible
    (E : Type)
    (penitent : E)
    (canSpeakUnaided canUseSigns permittedAlternative : E → Prop)
    (limitation : ¬ canSpeakUnaided penitent)
    (remainingAbility : canUseSigns penitent)
    (abilityRule : ∀ x, ¬ canSpeakUnaided x → canUseSigns x → permittedAlternative x)
    : permittedAlternative penitent := abilityRule penitent limitation remainingAbility

/-- ST Suppl. 9.3. Priority of the act in necessity (reply 3). -/
theorem absence_of_the_ordinary_minister_does_not_imply_a_requirement_to_send_a_letter
    (E : Type)
    (emergency : E)
    (ordinaryAbsent mayDiscloseLocally mustWrite : E → Prop)
    (absence : ordinaryAbsent emergency)
    (localAlternative : mayDiscloseLocally emergency)
    (priorityOfAct : ∀ x, mayDiscloseLocally x → ¬ mustWrite x)
    : ordinaryAbsent emergency ∧ ¬ mustWrite emergency := ⟨absence, priorityOfAct emergency localAlternative⟩

/-- ST Suppl. 9.4. The first objection about the sixteen conditions (objection 1). -/
theorem the_objection_from_distinct_virtues_depends_on_excluding_shared_conditions_of_action
    (E F : Type)
    (firmness : E)
    (fortitude penance : F)
    (properTo qualifies : E → F → Prop)
    (homeVirtue : properTo firmness fortitude)
    (differentVirtues : fortitude ≠ penance)
    (exclusivity : ∀ x y z, properTo x y → y ≠ z → ¬ qualifies x z)
    : ¬ qualifies firmness penance := exclusivity firmness fortitude penance homeVirtue differentVirtues

/-- ST Suppl. 9.4. Two expressions of freedom from mixture (objection 2). -/
theorem purity_and_simplicity_would_be_redundant_if_they_excluded_exactly_the_same_defect
    (E : Type)
    (pure simple freeOfMixture : E → Prop)
    (purity : ∀ x, pure x ↔ freeOfMixture x)
    (simplicity : ∀ x, simple x ↔ freeOfMixture x)
    : ∀ x, pure x ↔ simple x := fun x => (purity x).trans (simplicity x).symm

/-- ST Suppl. 9.4. Frequency and a single fault (objection 3). -/
theorem one_time_sufficiency_defeats_frequency_as_a_necessary_condition
    (E : Type)
    (singleConfession : E)
    (sufficient repeated : E → Prop)
    (oneFaultOneDisclosure : sufficient singleConfession)
    (single : ¬ repeated singleConfession)
    : ¬ (∀ x, sufficient x → repeated x) := fun h => single (h singleConfession oneFaultOneDisclosure)

/-- ST Suppl. 9.4. A public work after a private disclosure (objection 4). -/
theorem a_public_satisfaction_would_require_a_public_confession_only_if_the_modes_must_match
    (E : Type)
    (caseOfPenance : E)
    (publicSatisfaction publicConfession : E → Prop)
    (knownWork : publicSatisfaction caseOfPenance)
    (proposedParity : ∀ x, publicSatisfaction x → publicConfession x)
    : publicConfession caseOfPenance := proposedParity caseOfPenance knownWork

/-- ST Suppl. 9.4. Bodily tears and control (objection 5). -/
theorem involuntary_tears_could_not_be_an_unconditional_requirement_under_the_ability_principle
    (E : Type)
    (penitent : E)
    (canProduceBodilyTears mustProduceBodilyTears : E → Prop)
    (noControl : ¬ canProduceBodilyTears penitent)
    (possibleDuty : ∀ x, mustProduceBodilyTears x → canProduceBodilyTears x)
    : ¬ mustProduceBodilyTears penitent := fun h => noControl (possibleDuty penitent h)

/-- ST Suppl. 9.4. Participation and command (reply 1). -/
theorem a_condition_primarily_belonging_to_one_virtue_can_be_present_in_another_virtues_act
    (E F : Type)
    (first second : E)
    (quality : F)
    (primarilyHas sharesByParticipation : E → F → Prop)
    (homeVirtue : primarilyHas first quality)
    (participation : sharesByParticipation second quality)
    (distinction : first ≠ second)
    : ∃ x y, x ≠ y ∧ primarilyHas x quality ∧ sharesByParticipation y quality := ⟨first, second, distinction, homeVirtue, participation⟩

/-- ST Suppl. 9.4. Purity of aim and simplicity of account (reply 2). -/
theorem a_right_intention_and_the_omission_of_irrelevant_matter_exclude_different_defects
    (E : Type)
    (account : E)
    (rightIntention addsIrrelevantMatter : E → Prop)
    (sincere : rightIntention account)
    (verbose : addsIrrelevantMatter account)
    : ¬ (∀ x, rightIntention x → ¬ addsIrrelevantMatter x) := fun h => h account sincere verbose

/-- ST Suppl. 9.4. Frequency as a condition of better practice (reply 3). -/
theorem a_feature_that_improves_confession_need_not_be_a_condition_of_its_validity
    (E : Type)
    (firstConfession : E)
    (succeeds frequent : E → Prop)
    (valid : succeeds firstConfession)
    (notRepeated : ¬ frequent firstConfession)
    : ∃ x, succeeds x ∧ ¬ frequent x := ⟨firstConfession, valid, notRepeated⟩

/-- ST Suppl. 9.4. Why public satisfaction differs from public accusation (reply 4). -/
theorem the_public_performance_of_a_work_does_not_determine_the_historical_fault_for_which_it_was_imposed
    (E F : Type)
    (first second : E)
    (visibleWork : E → F)
    (underlyingFault : E → Nat)
    (sameWork : visibleWork first = visibleWork second)
    (differentFault : underlyingFault first ≠ underlyingFault second)
    : ¬ (∀ x y, visibleWork x = visibleWork y → underlyingFault x = underlyingFault y) := fun h => differentFault (h first second sameWork)

/-- ST Suppl. 9.4. Tears of the mind (reply 5). -/
theorem interior_sorrow_can_satisfy_the_poetic_condition_without_a_physical_expression
    (E : Type)
    (penitent : E)
    (mournsInMind bodilyTears : E → Prop)
    (interiorGrief : mournsInMind penitent)
    (bodilyAbsence : ¬ bodilyTears penitent)
    : ∃ x, mournsInMind x ∧ ¬ bodilyTears x := ⟨penitent, interiorGrief, bodilyAbsence⟩

end Aquinas.Supplement
