import Scholasticism.Aquinas.SupplementPersonalGraceAndOffice

namespace Aquinas.Supplement

/-- ST Suppl. 20.1. The indefinite wording of John 20 (objection 1). -/
theorem an_unrestricted_reading_of_the_apostolic_commission_extends_ordinary_exercise_to_every_subject
    (E F : Type)
    (priest : E)
    (holdsOrder : E → Prop)
    (canAbsolve : E → F → Prop)
    (ordination : holdsOrder priest)
    (unrestrictedReading : ∀ x y, holdsOrder x → canAbsolve x y)
    : ∀ y, canAbsolve priest y := fun y => unrestrictedReading priest y ordination

/-- ST Suppl. 20.1. Keys and locks of the same kind (objection 2). -/
theorem the_same_kind_of_obstacle_would_give_universal_scope_only_if_same_kind_guaranteed_access
    (E F : Type)
    (priest : E)
    (first second : F)
    (sameKindOfObstacle : F → F → Prop)
    (canAbsolve : E → F → Prop)
    (firstCase : canAbsolve priest first)
    (sameLock : sameKindOfObstacle first second)
    (analogy : ∀ x y z, sameKindOfObstacle y z → canAbsolve x y → canAbsolve x z)
    : canAbsolve priest second := analogy priest first second sameLock firstCase

/-- ST Suppl. 20.1. The Levitical examination for leprosy (objection 3). -/
theorem perfection_of_a_new_office_preserves_unrestricted_scope_only_under_a_scope_preservation_rule
    (E : Type)
    (oldOffice newOffice : E)
    (morePerfect : E → E → Prop)
    (universalScope : E → Prop)
    (leviticalPractice : universalScope oldOffice)
    (superiority : morePerfect newOffice oldOffice)
    (scopeRule : ∀ x y, morePerfect x y → universalScope y → universalScope x)
    : universalScope newOffice := scopeRule newOffice oldOffice superiority leviticalPractice

/-- ST Suppl. 20.1. A medieval canon concerning another’s parishioner (contrary argument 1). -/
theorem the_canonical_restriction_on_anothers_parishioner_excludes_a_universal_ordinary_competence
    (E F : Type)
    (priest : E)
    (outsider : F)
    (assignedTo ordinarilyAbsolvableBy : F → E → Prop)
    (otherParish : ¬ assignedTo outsider priest)
    (canon : ∀ p m, ordinarilyAbsolvableBy p m → assignedTo p m)
    : ¬ (∀ p, ordinarilyAbsolvableBy p priest) := fun h => the_breadth_of_an_office_limits_its_ordinary_exercise E F priest outsider assignedTo ordinarilyAbsolvableBy otherParish canon (h outsider)

/-- ST Suppl. 20.1. The ordering of judgment (contrary argument 2). -/
theorem a_spiritual_judgment_subject_to_allocation_excludes_a_judge_without_the_allocation
    (E F : Type)
    (judge : E)
    (litigant : F)
    (allocated hears : E → F → Prop)
    (outsideCase : ¬ allocated judge litigant)
    (orderedJudgment : ∀ x y, hears x y → allocated x y)
    : ¬ hears judge litigant := fun h => outsideCase (orderedJudgment judge litigant h)

/-- ST Suppl. 20.1. The common commission and the singular commission (reply 1). -/
theorem equal_priestly_order_and_unequal_jurisdiction_can_coexist
    (E F : Type)
    (first second : E)
    (person : F)
    (priest : E → Prop)
    (hasJurisdiction : E → F → Prop)
    (commonOrder : priest first ∧ priest second)
    (differentScope : hasJurisdiction first person ∧ ¬ hasJurisdiction second person)
    : ¬ (∀ x y p, priest x → priest y → (hasJurisdiction x p ↔ hasJurisdiction y p)) := fun h => differentScope.2 ((h first second person commonOrder.1 commonOrder.2).mp differentScope.1)

/-- ST Suppl. 20.1. The lock proper to this key (reply 2). -/
theorem a_person_outside_the_ministers_jurisdiction_lacks_the_proper_matter_for_ordinary_exercise
    (E F : Type)
    (minister : E)
    (person : F)
    (jurisdiction properMatter ordinaryExercise : E → F → Prop)
    (outside : ¬ jurisdiction minister person)
    (materialRule : ∀ x y, properMatter x y → jurisdiction x y)
    (operation : ∀ x y, ordinaryExercise x y → properMatter x y)
    : ¬ ordinaryExercise minister person := fun h => outside (materialRule minister person (operation minister person h))

/-- ST Suppl. 20.1. The organization of different peoples (reply 3). -/
theorem plurality_of_peoples_defeats_an_inference_premised_on_one_people_and_one_temple
    (E : Type)
    (israel church : E)
    (singlePeople oneTemple : E → Prop)
    (oldArrangement : singlePeople israel ∧ oneTemple israel)
    (manyPeoples : ¬ singlePeople church)
    : ¬ (∀ x, singlePeople x ∧ oneTemple x) ∧ israel ≠ church := ⟨fun h => manyPeoples (h church).1, fun h => manyPeoples (h ▸ oldArrangement.1)⟩

/-- ST Suppl. 20.2. A priest implicated in the same wrong (objection 1). -/
theorem a_priest_complicit_in_an_offense_would_lack_capacity_only_if_fitness_for_judgment_were_a_condition_of_validity
    (E F : Type)
    (priest : E)
    (offense : F)
    (complicit mayFittinglyHear canValidlyAbsolve : E → F → Prop)
    (sharedFault : complicit priest offense)
    (augustine : ∀ x f, complicit x f → ¬ mayFittinglyHear x f)
    (supposedNecessity : ∀ x f, canValidlyAbsolve x f → mayFittinglyHear x f)
    : ¬ canValidlyAbsolve priest offense := fun h => augustine priest offense sharedFault (supposedNecessity priest offense h)

/-- ST Suppl. 20.2. A fault and its accompanying impediment (objection 2). -/
theorem inability_to_remove_an_attached_irregularity_excludes_absolution_only_if_the_effects_are_inseparable
    (E : Type)
    (caseWithIrregularity : E)
    (canRemoveIrregularity canAbsolveGuilt : E → Prop)
    (limitedPower : ¬ canRemoveIrregularity caseWithIrregularity)
    (inseparability : ∀ x, canAbsolveGuilt x → canRemoveIrregularity x)
    : ¬ canAbsolveGuilt caseWithIrregularity := fun h => limitedPower (inseparability caseWithIrregularity h)

/-- ST Suppl. 20.2. The earlier judges as a figure (objection 3). -/
theorem the_earlier_division_of_difficult_cases_supports_referral_if_the_relevant_jurisdiction_is_reserved
    (E : Type)
    (caseAtIssue : E)
    (reserved referred : E → Prop)
    (difficultCase : reserved caseAtIssue)
    (jurisdictionRule : ∀ x, reserved x → referred x)
    : referred caseAtIssue := jurisdictionRule caseAtIssue difficultCase

/-- ST Suppl. 20.2. The principal charge and its accessory (contrary argument 1). -/
theorem assigning_the_principal_end_and_its_prerequisites_extends_to_absolution_for_eucharistic_reception
    (E : Type)
    (priest : E)
    (dispensatoryOffice absolvesInPrinciple : E → Prop)
    (eucharist : dispensatoryOffice priest)
    (accessory : ∀ x, dispensatoryOffice x → absolvesInPrinciple x)
    : absolvesInPrinciple priest := accessory priest eucharist

/-- ST Suppl. 20.2. The range of sacramental grace (contrary argument 2). -/
theorem grace_as_remedy_for_each_fault_gives_the_sacramental_ministry_a_common_end_across_faults
    (E F : Type)
    (priest : E)
    (administersGrace : E → Prop)
    (reachedByGrace : F → Prop)
    (orderExtendsTo : E → F → Prop)
    (ministry : administersGrace priest)
    (sufficiency : ∀ f, reachedByGrace f)
    (rule : ∀ x f, administersGrace x → reachedByGrace f → orderExtendsTo x f)
    : ∀ f, orderExtendsTo priest f := fun f => rule priest f ministry (sufficiency f)

/-- ST Suppl. 20.2. The historical distinction between fittingness and validity (reply 1). -/
theorem a_rule_against_hearing_an_accomplice_can_coexist_with_validity_in_the_historical_case
    (E : Type)
    (encounter : E)
    (oughtToHear validIfDone : E → Prop)
    (directionToRefer : ¬ oughtToHear encounter)
    (efficacyInText : validIfDone encounter)
    : ¬ (∀ x, validIfDone x → oughtToHear x) := fun h => directionToRefer (h encounter efficacyInText)

/-- ST Suppl. 20.2. Two kinds of ancillary defect (reply 2). -/
theorem remission_of_homicide_can_leave_irregularity_and_excommunication_can_impose_a_prior_step
    (E : Type)
    (homicideCase excommunicateCase : E)
    (guiltRemitted retainsIrregularity requiresPriorRelease : E → Prop)
    (homicide : guiltRemitted homicideCase ∧ retainsIrregularity homicideCase)
    (priorRelease : requiresPriorRelease excommunicateCase)
    : ¬ (∀ x, guiltRemitted x → ¬ retainsIrregularity x) ∧ requiresPriorRelease excommunicateCase := ⟨fun h => h homicideCase homicide.1 homicide.2, priorRelease⟩

/-- ST Suppl. 20.2. Reservation by a superior (reply 3). -/
theorem the_limit_on_an_ordinary_priest_in_the_exodus_analogy_reaches_a_reserved_case
    (E F : Type)
    (ordinary : E)
    (graveCase : F)
    (reserved : F → Prop)
    (speciallyAuthorized mayResolve : E → F → Prop)
    (reservation : reserved graveCase)
    (noDelegation : ¬ speciallyAuthorized ordinary graveCase)
    (condition : ∀ x c, reserved c → mayResolve x c → speciallyAuthorized x c)
    : ¬ mayResolve ordinary graveCase := a_reserved_case_requires_a_wider_assignment E F ordinary graveCase reserved speciallyAuthorized mayResolve reservation noDelegation condition

/-- ST Suppl. 20.3. A superior as proper matter (objection 1). -/
theorem lack_of_subjection_in_the_relevant_respect_precludes_sacramental_judgment_in_that_respect
    (E : Type)
    (priest superior : E)
    (subjectTo canJudge : E → E → Prop)
    (noSubjection : ¬ subjectTo superior priest)
    (matter : ∀ x y, canJudge x y → subjectTo y x)
    : ¬ canJudge priest superior := fun h => noSubjection (matter priest superior h)

/-- ST Suppl. 20.3. The hierarchy of angels (objection 2). -/
theorem the_angelic_pattern_extends_to_confession_only_under_a_common_rule_about_hierarchical_subordination
    (E : Type)
    (lower higher : E)
    (canAbsolve couldIlluminateUpward : E → E → Prop)
    (angelicPattern : ¬ couldIlluminateUpward lower higher)
    (analogy : ∀ x y, canAbsolve x y → couldIlluminateUpward x y)
    : ¬ canAbsolve lower higher := fun h => angelicPattern (analogy lower higher h)

/-- ST Suppl. 20.3. From the external forum to conscience (objection 3). -/
theorem a_bar_in_the_external_forum_transfers_to_conscience_only_if_both_forums_share_the_same_jurisdiction_relation
    (E : Type)
    (priest superior : E)
    (mayActExternally mayHearConfession : E → E → Prop)
    (externalLimit : ¬ mayActExternally priest superior)
    (transfer : ∀ x y, mayHearConfession x y → mayActExternally x y)
    : ¬ mayHearConfession priest superior := fun h => externalLimit (transfer priest superior h)

/-- ST Suppl. 20.3. A remedy for the superior’s own fault (contrary argument 1). -/
theorem a_superior_needing_absolution_and_unable_to_absolve_himself_requires_another_minister_if_the_remedy_is_available
    (E : Type)
    (superior : E)
    (canAbsolve : E → E → Prop)
    (availability : ∃ x, canAbsolve x superior)
    (selfJudgment : ¬ canAbsolve superior superior)
    : ∃ x, x ≠ superior ∧ canAbsolve x superior := by
  obtain ⟨x, h⟩ := availability
  exact ⟨x, fun hx => selfJudgment (hx ▸ h), h⟩

/-- ST Suppl. 20.3. A superior asking for the Eucharist (contrary argument 2). -/
theorem the_comparison_with_eucharistic_ministry_supports_absolution_when_the_superior_submits
    (E : Type)
    (priest superior : E)
    (mayCommunicate submitsTo mayAbsolve : E → E → Prop)
    (eucharist : mayCommunicate priest superior)
    (submission : submitsTo superior priest)
    (orderedRemedy : ∀ x y, mayCommunicate x y → submitsTo y x → mayAbsolve x y)
    : mayAbsolve priest superior := orderedRemedy priest superior eucharist submission

/-- ST Suppl. 20.3. Two respects of subordination (reply 1). -/
theorem hierarchical_superiority_and_subjection_as_a_penitent_are_different_relations
    (E : Type)
    (bishop priest : E)
    (higherInOffice subjectAsPenitent : E → E → Prop)
    (rank : higherInOffice bishop priest)
    (submission : subjectAsPenitent bishop priest)
    : ¬ (∀ x y, higherInOffice x y → ¬ subjectAsPenitent x y) := fun h => h bishop priest rank submission

/-- ST Suppl. 20.3. A feature absent from the angelic case (reply 2). -/
theorem a_human_need_absent_in_angelic_superiors_prevents_the_unqualified_transfer_of_the_analogy
    (E : Type)
    (human angel : E)
    (hasDefectForSubmission : E → Prop)
    (humanFallibility : hasDefectForSubmission human)
    (angelicLimit : ¬ hasDefectForSubmission angel)
    : ¬ (∀ x y, hasDefectForSubmission x ↔ hasDefectForSubmission y) := fun h => angelicLimit ((h human angel).mp humanFallibility)

/-- ST Suppl. 20.3. Before God and before a human court (reply 3). -/
theorem the_superior_can_delegate_absolution_in_conscience_without_the_corresponding_self_excommunication_in_the_external_forum
    (E : Type)
    (prelate : E)
    (mayDelegateOwnAbsolution mayDelegateOwnExcommunication : E → Prop)
    (conscience : mayDelegateOwnAbsolution prelate)
    (externalLimit : ¬ mayDelegateOwnExcommunication prelate)
    : ¬ (∀ x, mayDelegateOwnAbsolution x → mayDelegateOwnExcommunication x) := fun h => externalLimit (h prelate conscience)

end Aquinas.Supplement
