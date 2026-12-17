import Scholasticism.Aquinas.SupplementContrition

namespace Aquinas.Supplement

/-- ST Suppl. 6.1. Confession as a condition of the minister’s judgment. -/
theorem a_ministers_suited_remedy_presupposes_disclosure_of_a_hidden_fault
    (E : Type)
    (fault : E)
    (suitedRemedy knownToMinister hiddenDisclosed : E → Prop)
    (remedy : suitedRemedy fault)
    (judgmentRule : ∀ x, suitedRemedy x → knownToMinister x)
    (access : ∀ x, knownToMinister x → hiddenDisclosed x)
    : hiddenDisclosed fault := access fault (judgmentRule fault remedy)

/-- ST Suppl. 6.2. Divine institution and natural law. -/
theorem sacramental_necessity_derives_from_divine_institution
    (E : Type)
    (confession : E)
    (sacramentallyRequired divinelyInstituted arisesFromNature : E → Prop)
    (necessity : sacramentallyRequired confession)
    (institution : ∀ x, sacramentallyRequired x → divinelyInstituted x)
    (reserved : ∀ x, divinelyInstituted x → ¬ arisesFromNature x)
    : divinelyInstituted confession ∧ ¬ arisesFromNature confession := ⟨institution confession necessity, reserved confession (institution confession necessity)⟩

/-- ST Suppl. 6.3. The two grounds of obligation. -/
theorem the_historical_general_precept_and_the_need_for_a_remedy_have_different_scope
    (E : Type)
    (baptized : E)
    (underGeneralStatute postBaptismalMortal requiresRemedy : E → Prop)
    (subject : underGeneralStatute baptized)
    (innocence : ¬ postBaptismalMortal baptized)
    (medicinal : ∀ x, requiresRemedy x → postBaptismalMortal x)
    : underGeneralStatute baptized ∧ ¬ requiresRemedy baptized := ⟨subject, fun h => innocence (medicinal baptized h)⟩

/-- ST Suppl. 6.4. Agreement of word and conscience. -/
theorem a_statement_at_variance_with_conscience_fails_as_self_disclosure
    (E F : Type)
    (statement : E)
    (professed heldInConscience : E → F)
    (authentic : E → Prop)
    (different : professed statement ≠ heldInConscience statement)
    (manifestation : ∀ s, authentic s → professed s = heldInConscience s)
    : ¬ authentic statement := fun h => different (manifestation statement h)

/-- ST Suppl. 6.5. Affirmative precepts and their time of fulfillment. -/
theorem a_standing_purpose_and_its_immediately_due_execution_can_diverge
    (E : Type)
    (occasion : E)
    (purposeRequired dueNow urgency : E → Prop)
    (intention : purposeRequired occasion)
    (noUrgency : ¬ urgency occasion)
    (affirmative : ∀ t, dueNow t → urgency t)
    : purposeRequired occasion ∧ ¬ dueNow occasion := ⟨intention, fun h => noUrgency (affirmative occasion h)⟩

/-- ST Suppl. 6.6. Sacramental institution and an ecclesiastical determination. -/
theorem dispensing_from_a_schedule_does_not_confer_power_to_abolish_a_sacrament
    (E : Type)
    (pope christ : E)
    (canRelaxSchedule altersInstitution possessesExcellence : E → Prop)
    (discipline : canRelaxSchedule pope)
    (institution : ∀ x, altersInstitution x → possessesExcellence x)
    (unique : ∀ x, possessesExcellence x → x = christ)
    (distinct : pope ≠ christ)
    : canRelaxSchedule pope ∧ ¬ altersInstitution pope := ⟨discipline, fun h => distinct (unique pope (institution pope h))⟩

/-- ST Suppl. 7.1. The aspects expressed by a definition. -/
theorem a_definition_can_mark_the_kind_object_and_motive_of_confession
    (E : Type)
    (act : E)
    (discloses hiddenSin hopedPardon actKind objectIdentified motiveIdentified : E → Prop)
    (opening : discloses act)
    (illness : hiddenSin act)
    (hope : hopedPardon act)
    (genus : ∀ x, discloses x → actKind x)
    (object : ∀ x, hiddenSin x → objectIdentified x)
    (cause : ∀ x, hopedPardon x → motiveIdentified x)
    : actKind act ∧ objectIdentified act ∧ motiveIdentified act := ⟨genus act opening, object act illness, cause act hope⟩

/-- ST Suppl. 7.2. An act good in kind and its circumstances. -/
theorem truthful_disclosure_can_be_good_in_kind_without_all_due_circumstances
    (E : Type)
    (act : E)
    (disclosesTruth goodInKind circumstancesDue fullyVirtuous : E → Prop)
    (truth : disclosesTruth act)
    (species : ∀ x, disclosesTruth x → goodInKind x)
    (defect : ¬ circumstancesDue act)
    (complete : ∀ x, fullyVirtuous x → circumstancesDue x)
    : goodInKind act ∧ ¬ fullyVirtuous act := ⟨species act truth, fun h => defect (complete act h)⟩

/-- ST Suppl. 7.3. A specific virtue beyond truthfulness. -/
theorem the_special_object_specifies_confession_as_an_act_of_penance
    (E : Type)
    (confession : E)
    (truthful directedToRemission : E → Prop)
    (specialDifficulty belongsToPenance : E → Prop)
    (matter : truthful confession)
    (endNature : directedToRemission confession)
    (arduous : ∀ x, truthful x → directedToRemission x → specialDifficulty x)
    (virtue : ∀ x, directedToRemission x → specialDifficulty x → belongsToPenance x)
    : belongsToPenance confession := virtue confession endNature (arduous confession matter endNature)

/-- ST Suppl. 8.1. The ordinary recipient of sacramental confession. -/
theorem the_ordinary_sacramental_minister_has_priestly_office
    (E : Type)
    (minister : E)
    (dispensesPenance ministersToBody priest : E → Prop)
    (office : dispensesPenance minister)
    (sacramental : ∀ x, dispensesPenance x → ministersToBody x)
    (order : ∀ x, ministersToBody x → priest x)
    : priest minister := order minister (sacramental minister office)

/-- ST Suppl. 8.2. A lay recipient in necessity. -/
theorem a_lay_recipient_in_necessity_and_the_ordinary_office_are_distinct
    (E : Type)
    (layPerson : E)
    (necessityRecipient hears ordinaryOffice priest : E → Prop)
    (need : necessityRecipient layPerson)
    (substitute : ∀ x, necessityRecipient x → hears x)
    (lay : ¬ priest layPerson)
    (ordinary : ∀ x, ordinaryOffice x → priest x)
    : hears layPerson ∧ ¬ ordinaryOffice layPerson := ⟨substitute layPerson need, fun h => lay (ordinary layPerson h)⟩

/-- ST Suppl. 8.3. Venial faults and confession to a layperson. -/
theorem venial_fault_does_not_itself_create_a_need_for_ecclesial_reconciliation
    (E : Type)
    (fault : E)
    (venial separates requiresReconciliation : E → Prop)
    (kind : venial fault)
    (communion : ∀ f, venial f → ¬ separates f)
    (remedy : ∀ f, requiresReconciliation f → separates f)
    : ¬ requiresReconciliation fault := fun h => communion fault kind (remedy fault h)

/-- ST Suppl. 8.4. Order and jurisdiction in the forum of penance. -/
theorem authority_to_absolve_presupposes_jurisdiction_to_bind
    (E : Type)
    (priest : E)
    (canAbsolve canBind hasJurisdiction : E → Prop)
    (absolution : canAbsolve priest)
    (satisfaction : ∀ x, canAbsolve x → canBind x)
    (jurisdiction : ∀ x, canBind x → hasJurisdiction x)
    : hasJurisdiction priest := jurisdiction priest (satisfaction priest absolution)

/-- ST Suppl. 8.5. Commission and removal of a distinct impediment. -/
theorem delegated_jurisdiction_can_remedy_a_lack_of_local_authority
    (E : Type)
    (delegate superior : E)
    (hasImmediateJurisdiction canCommission : E → Prop)
    (appointed authorizedBy : E → E → Prop)
    (ordinary : hasImmediateJurisdiction superior)
    (assignment : appointed superior delegate)
    (delegable : ∀ x, hasImmediateJurisdiction x → canCommission x)
    (transfer : ∀ x y, canCommission x → appointed x y → authorizedBy y x)
    : authorizedBy delegate superior := transfer superior delegate (delegable superior ordinary) assignment

/-- ST Suppl. 8.6. The article’s exception for danger of death. -/
theorem necessity_can_activate_a_priests_power_despite_local_restriction
    (E : Type)
    (minister : E)
    (holdsKeys normalLocalJurisdiction emergency permittedInEmergency : E → Prop)
    (order : holdsKeys minister)
    (limited : ¬ normalLocalJurisdiction minister)
    (danger : emergency minister)
    (rule : ∀ x, holdsKeys x → emergency x → permittedInEmergency x)
    : permittedInEmergency minister ∧ ¬ normalLocalJurisdiction minister := ⟨rule minister order danger, limited⟩

/-- ST Suppl. 8.7. Satisfaction as debt and as remedy. -/
theorem medicinal_satisfaction_has_a_measure_beyond_comparative_debt
    (E F : Type)
    (first second : E)
    (severity remedyNeed : E → F)
    (ordered : F → F → Prop)
    (debt : ordered (severity first) (severity second))
    (treatment : ¬ ordered (remedyNeed first) (remedyNeed second))
    : ¬ (∀ x y, ordered (severity x) (severity y) → ordered (remedyNeed x) (remedyNeed y)) := fun oneMeasure => treatment (oneMeasure first second debt)

/-- ST Suppl. 9.1. The act of confession and an obstacle to its fruit. -/
theorem confession_can_be_validly_made_while_its_fruit_is_obstructed
    (E : Type)
    (act : E)
    (truthfullyDiscloses submittedToKeys confesses obstacle obtainsFruit : E → Prop)
    (disclosure : truthfullyDiscloses act)
    (submission : submittedToKeys act)
    (actRule : ∀ x, truthfullyDiscloses x → submittedToKeys x → confesses x)
    (disposition : obstacle act)
    (impediment : ∀ x, obstacle x → ¬ obtainsFruit x)
    : confesses act ∧ ¬ obtainsFruit act := ⟨actRule act disclosure submission, impediment act disposition⟩

/-- ST Suppl. 9.2. Integrity and the physician’s comparison. -/
theorem a_hidden_remembered_fault_breaks_the_integrity_of_confession
    (E : Type)
    (fault : E)
    (remembered disclosed : E → Prop)
    (completeAccount : Prop)
    (memory : remembered fault)
    (withheld : ¬ disclosed fault)
    (allRelevant : completeAccount → ∀ x, remembered x → disclosed x)
    : ¬ completeAccount := fun h => withheld (allRelevant h fault memory)

/-- ST Suppl. 9.3. Vocal confession and substitute signs. -/
theorem ordinary_speech_is_the_determined_mode_of_sacramental_manifestation
    (E : Type)
    (speech sign : E)
    (customary alternative : E → Prop)
    (primaryMode : E → Prop)
    (ordinary : customary speech)
    (supply : alternative sign)
    (institution : ∀ x, customary x → primaryMode x)
    (substitute : ∀ x, alternative x → ¬ primaryMode x)
    : primaryMode speech ∧ ¬ primaryMode sign := ⟨institution speech ordinary, substitute sign supply⟩

/-- ST Suppl. 9.4. Conditions of confession. -/
theorem integrity_and_frequency_have_different_status_as_conditions
    (E : Type)
    (complete frequent : E)
    (essential conducive : E → Prop)
    (requiredForValidity : E → Prop)
    (integral : essential complete)
    (often : conducive frequent)
    (fittingOnly : ¬ essential frequent)
    (necessity : ∀ x, requiredForValidity x ↔ essential x)
    : requiredForValidity complete ∧ conducive frequent ∧ ¬ requiredForValidity frequent := ⟨(necessity complete).mpr integral, often, fun h => fittingOnly ((necessity frequent).mp h)⟩

/-- ST Suppl. 10.1. Intended confession, actual confession and its fruit. -/
theorem later_confession_can_increase_grace_after_prior_remission
    (E : Type)
    (penitent : E)
    (earlierRemission actualConfession noObstacle growthInGrace : E → Prop)
    (prior : earlierRemission penitent)
    (exercise : actualConfession penitent)
    (disposition : noObstacle penitent)
    (sacrament : ∀ x, actualConfession x → noObstacle x → growthInGrace x)
    : earlierRemission penitent ∧ growthInGrace penitent := ⟨prior, sacrament penitent exercise disposition⟩

/-- ST Suppl. 10.2. Different effects on penalty. -/
theorem release_from_eternal_penalty_can_coexist_with_a_measurable_temporal_debt
    (E : Type)
    (penitent : E)
    (absolved eternalDebt residualDebt madeProportionate : E → Prop)
    (keys : absolved penitent)
    (eternal : ∀ x, absolved x → ¬ eternalDebt x)
    (remainder : residualDebt penitent)
    (moderation : ∀ x, absolved x → residualDebt x → madeProportionate x)
    : ¬ eternalDebt penitent ∧ madeProportionate penitent := ⟨eternal penitent keys, moderation penitent keys remainder⟩

/-- ST Suppl. 10.3. Why confession is said to open Paradise. -/
theorem removing_the_two_named_obstacles_opens_the_way_to_paradise
    (E : Type)
    (person : E)
    (blocked guilt outstandingPenalty : E → Prop)
    (division : ∀ x, blocked x → guilt x ∨ outstandingPenalty x)
    (forgiveness : ¬ guilt person)
    (satisfaction : ¬ outstandingPenalty person)
    : ¬ blocked person := fun h => (division person h).elim forgiveness satisfaction

/-- ST Suppl. 10.4. Sacramental hope. -/
theorem submission_to_the_keys_locates_hope_in_christs_passion
    (E : Type)
    (penitent : E)
    (submitsToKeys reachesChristsRemedy hasGroundForHope : E → Prop)
    (confession : submitsToKeys penitent)
    (dependence : ∀ x, submitsToKeys x → reachesChristsRemedy x)
    (hope : ∀ x, reachesChristsRemedy x → hasGroundForHope x)
    : hasGroundForHope penitent := hope penitent (dependence penitent confession)

/-- ST Suppl. 10.5. An honestly forgotten sin. -/
theorem forgetfulness_preserves_general_submission_but_omits_particular_shame
    (E : Type)
    (forgotten : E)
    (submittedGenerally remembered specificallyConfessed undergoesShame : E → Prop)
    (submission : submittedGenerally forgotten)
    (absence : ¬ remembered forgotten)
    (expression : ∀ x, specificallyConfessed x → remembered x)
    (shame : ∀ x, undergoesShame x → specificallyConfessed x)
    : submittedGenerally forgotten ∧ ¬ undergoesShame forgotten := ⟨submission, fun h => absence (expression forgotten (shame forgotten h))⟩

end Aquinas.Supplement
