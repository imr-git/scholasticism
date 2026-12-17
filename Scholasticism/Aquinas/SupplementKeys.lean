import Scholasticism.Aquinas.SupplementSatisfaction

namespace Aquinas.Supplement

/-- ST Suppl. 17.1. The metaphor of the key. -/
theorem the_ministerial_key_depends_on_christs_principal_causality
    (E F : Type)
    (christ minister : E)
    (obstruction : F)
    (empowers : E → E → Prop)
    (instrumentCanRemove : E → F → Prop)
    (principalCanRemove : E → F → Prop)
    (passion : principalCanRemove christ obstruction)
    (office : empowers christ minister)
    (application : ∀ p i f, principalCanRemove p f → empowers p i → instrumentCanRemove i f)
    : instrumentCanRemove minister obstruction := application christ minister obstruction passion office

/-- ST Suppl. 17.2. Defining a power by its acts. -/
theorem reception_by_a_judicial_key_presupposes_assessment_of_fitness
    (E F : Type)
    (judge : E)
    (candidate : F)
    (receives judgesFit exercisesKey : E → F → Prop)
    (admission : receives judge candidate)
    (judiciary : ∀ x y, receives x y → exercisesKey x y)
    (measure : ∀ x y, exercisesKey x y → judgesFit x y)
    : judgesFit judge candidate := measure judge candidate (judiciary judge candidate admission)

/-- ST Suppl. 17.3. The two keys as acts. -/
theorem discerning_and_absolving_are_two_acts_of_one_authority
    (E F : Type)
    (assessment absolution : E)
    (authority : E → F)
    (source : F)
    (presupposes : E → E → Prop)
    (judging : authority assessment = source)
    (releasing : authority absolution = source)
    (order : presupposes absolution assessment)
    : authority assessment = authority absolution ∧ presupposes absolution assessment := ⟨judging.trans releasing.symm, order⟩

/-- ST Suppl. 18.1. Preparation and the effect upon guilt. -/
theorem recipient_preparation_does_not_exclude_instrumental_remission
    (E : Type)
    (penitent : E)
    (prepared receivesAbsolution graceApplied guiltRemitted : E → Prop)
    (disposition : prepared penitent)
    (sacrament : receivesAbsolution penitent)
    (instrument : ∀ x, prepared x → receivesAbsolution x → graceApplied x)
    (effect : ∀ x, graceApplied x → guiltRemitted x)
    : guiltRemitted penitent := effect penitent (instrument penitent disposition sacrament)

/-- ST Suppl. 18.2. The effect on a temporal penalty. -/
theorem the_keys_can_reduce_a_remaining_temporal_penalty
    (E : Type)
    (penitent : E)
    (eternalDebt temporalDebt receivesKeys mitigatedDebt : E → Prop)
    (remission : ¬ eternalDebt penitent)
    (remainder : temporalDebt penitent)
    (actual : receivesKeys penitent)
    (effect : ∀ x, temporalDebt x → receivesKeys x → mitigatedDebt x)
    : ¬ eternalDebt penitent ∧ mitigatedDebt penitent := ⟨remission, effect penitent remainder actual⟩

/-- ST Suppl. 18.3. Binding and loosing. -/
theorem determining_a_particular_penalty_differs_from_causing_guilt
    (E F : Type)
    (priest : E)
    (remedy : F)
    (assigns : E → F → Prop)
    (bindsTo : E → F → Prop)
    (producesGuilt : E → Prop)
    (decision : assigns priest remedy)
    (sentence : ∀ x p, assigns x p → bindsTo x p)
    (fault : ¬ producesGuilt priest)
    : bindsTo priest remedy ∧ ¬ producesGuilt priest := ⟨sentence priest remedy decision, fault⟩

/-- ST Suppl. 18.4. An instrument under the first agent and the measure of a remedy. -/
theorem prudential_mitigation_can_serve_the_remedial_end
    (E : Type)
    (fullMeasure : E)
    (wouldProduceDespair defeatsCure prudentToImpose : E → Prop)
    (fragility : wouldProduceDespair fullMeasure)
    (departure : ∀ p, wouldProduceDespair p → defeatsCure p)
    (prudence : ∀ p, prudentToImpose p → ¬ defeatsCure p)
    : ¬ prudentToImpose fullMeasure := fun h => prudence fullMeasure h (departure fullMeasure fragility)

/-- ST Suppl. 19.1. The figure of the keys. -/
theorem a_figure_of_heavenly_entry_differs_from_its_sacramental_opening
    (E : Type)
    (oldOffice : E)
    (figuresHeaven opensHeaven reachesHeavenlyReality : E → Prop)
    (figure : figuresHeaven oldOffice)
    (limit : ¬ reachesHeavenlyReality oldOffice)
    (key : ∀ x, opensHeaven x → reachesHeavenlyReality x)
    : figuresHeaven oldOffice ∧ ¬ opensHeaven oldOffice := ⟨figure, fun h => limit (key oldOffice h)⟩

/-- ST Suppl. 19.2. Christ’s key of excellence. -/
theorem the_same_opening_has_a_principal_and_a_ministerial_agent
    (E F : Type)
    (christ minister : E)
    (effect : F)
    (opensPrincipally opensMinisterially : E → F → Prop)
    (keyBearer : E → Prop)
    (head : opensPrincipally christ effect)
    (service : opensMinisterially minister effect)
    (scope : ∀ x f, opensPrincipally x f ∨ opensMinisterially x f → keyBearer x)
    : keyBearer christ ∧ keyBearer minister := ⟨scope christ effect (Or.inl head), scope minister effect (Or.inr service)⟩

/-- ST Suppl. 19.3. Jurisdiction and the key of order. -/
theorem an_external_jurisdiction_can_belong_to_a_nonpriest
    (E : Type)
    (official : E)
    (externalJurisdiction priest keyOfOrder : E → Prop)
    (office : externalJurisdiction official)
    (layOffice : ¬ priest official)
    (order : ∀ x, keyOfOrder x → priest x)
    : externalJurisdiction official ∧ ¬ keyOfOrder official := ⟨office, fun h => layOffice (order official h)⟩

/-- ST Suppl. 19.4. Grace in a person and instrumental appointment. -/
theorem personal_grace_alone_does_not_appoint_an_instrumental_minister
    (E : Type)
    (person : E)
    (holy ordained exercisesKeys : E → Prop)
    (grace : holy person)
    (lay : ¬ ordained person)
    (necessaryOffice : ∀ x, exercisesKeys x → ordained x)
    : holy person ∧ ¬ exercisesKeys person := ⟨grace, fun h => lay (necessaryOffice person h)⟩

/-- ST Suppl. 19.5. The sinful minister. -/
theorem privation_of_personal_grace_does_not_destroy_the_office
    (E : Type)
    (minister : E)
    (ordained hasPersonalGrace retainsKeys : E → Prop)
    (office : ordained minister)
    (privation : ¬ hasPersonalGrace minister)
    (appointment : ∀ x, ordained x → retainsKeys x)
    : retainsKeys minister ∧ ¬ hasPersonalGrace minister := ⟨appointment minister office, privation⟩

/-- ST Suppl. 19.6. The power of order and deprivation of subjects. -/
theorem loss_of_a_subject_can_prevent_exercise_while_the_power_remains
    (E F : Type)
    (minister : E)
    (subject : F)
    (retainsOrder : E → Prop)
    (hasJurisdiction canExercise : E → F → Prop)
    (order : retainsOrder minister)
    (deprivation : ¬ hasJurisdiction minister subject)
    (matter : ∀ x y, canExercise x y → hasJurisdiction x y)
    : retainsOrder minister ∧ ¬ canExercise minister subject := ⟨order, fun h => deprivation (matter minister subject h)⟩

/-- ST Suppl. 20.1. Jurisdiction over particular subjects. -/
theorem the_breadth_of_an_office_limits_its_ordinary_exercise
    (E F : Type)
    (minister : E)
    (outsider : F)
    (assignedTo exercisesNormally : F → E → Prop)
    (boundary : ¬ assignedTo outsider minister)
    (jurisdiction : ∀ p m, exercisesNormally p m → assignedTo p m)
    : ¬ exercisesNormally outsider minister := fun h => boundary (jurisdiction outsider minister h)

/-- ST Suppl. 20.2. Reserved cases in the historical penitential forum. -/
theorem a_reserved_case_requires_a_wider_assignment
    (E F : Type)
    (priest : E)
    (caseMatter : F)
    (reserved : F → Prop)
    (speciallyAuthorized mayResolve : E → F → Prop)
    (reservation : reserved caseMatter)
    (ordinaryOnly : ¬ speciallyAuthorized priest caseMatter)
    (special : ∀ x c, reserved c → mayResolve x c → speciallyAuthorized x c)
    : ¬ mayResolve priest caseMatter := fun h => ordinaryOnly (special priest caseMatter reservation h)

/-- ST Suppl. 20.3. A superior choosing a confessor. -/
theorem delegating_over_oneself_is_distinct_from_exercising_self_jurisdiction
    (E : Type)
    (superior confessor : E)
    (delegated absolves subjectTo : E → E → Prop)
    (commission : delegated superior confessor)
    (otherSubject : ∀ x y, absolves x y → subjectTo y x)
    (nonreflexive : ∀ x, ¬ subjectTo x x)
    : delegated superior confessor ∧ ¬ absolves superior superior := ⟨commission, fun h => nonreflexive superior (otherSubject superior superior h)⟩

/-- ST Suppl. 21.1. The senses of exclusion from communion. -/
theorem the_more_extensive_censure_includes_separation_from_sacramental_fruit
    (E : Type)
    (caseMatter : E)
    (majorCensure excludedFromSuffrages excludedFromFruit : E → Prop)
    (major : majorCensure caseMatter)
    (common : ∀ x, majorCensure x → excludedFromSuffrages x)
    (sacramental : ∀ x, majorCensure x → excludedFromFruit x)
    : excludedFromSuffrages caseMatter ∧ excludedFromFruit caseMatter := ⟨common caseMatter major, sacramental caseMatter major⟩

/-- ST Suppl. 21.2. The medicinal intention of exclusion. -/
theorem exclusion_can_be_intended_as_a_medicine_for_pride
    (E : Type)
    (exclusion : E)
    (inducesRecognition promotesReturn corrective : E → Prop)
    (occasion : inducesRecognition exclusion)
    (humility : ∀ x, inducesRecognition x → promotesReturn x)
    (endRule : ∀ x, promotesReturn x → corrective x)
    : corrective exclusion := endRule exclusion (humility exclusion occasion)

/-- ST Suppl. 21.3. Contumacy and the use of the stronger remedy. -/
theorem a_grave_offense_alone_does_not_supply_contumacy
    (E : Type)
    (offender : E)
    (grave persistsAfterWarning liableToCensure : E → Prop)
    (fault : grave offender)
    (submits : ¬ persistsAfterWarning offender)
    (lastResort : ∀ x, liableToCensure x → persistsAfterWarning x)
    : grave offender ∧ ¬ liableToCensure offender := ⟨fault, fun h => submits (lastResort offender h)⟩

/-- ST Suppl. 21.4. Several senses of an unjust censure. -/
theorem a_judges_ill_intention_and_the_effect_of_a_sentence_can_diverge
    (E : Type)
    (sentence : E)
    (improperMotive competent validInForum morallyWrong : E → Prop)
    (hatred : improperMotive sentence)
    (lawfulAct : competent sentence)
    (procedural : ∀ s, competent s → validInForum s)
    (ethics : ∀ s, improperMotive s → morallyWrong s)
    : validInForum sentence ∧ morallyWrong sentence := ⟨procedural sentence lawfulAct, ethics sentence hatred⟩

end Aquinas.Supplement
