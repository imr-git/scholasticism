import Scholasticism.Aquinas.SupplementBindingAndDiscretion

namespace Aquinas.Supplement

/-- ST Suppl. 19.1. The scope of the word order (objection 1). -/
theorem calling_both_offices_priesthoods_yields_a_common_key_only_if_the_rule_applies_to_every_priesthood
    (E : Type)
    (leviticalPriest : E)
    (ordained hasKey : E → Prop)
    (leviticalOrder : ordained leviticalPriest)
    (broadRule : ∀ x, ordained x → hasKey x)
    : hasKey leviticalPriest := broadRule leviticalPriest leviticalOrder

/-- ST Suppl. 19.1. The object of discernment (objection 2). -/
theorem authority_to_discern_and_judge_yields_a_heavenly_key_only_if_its_object_is_irrelevant
    (E : Type)
    (levite : E)
    (discerns judges hasKeyOfHeaven : E → Prop)
    (priestlyActs : discerns levite ∧ judges levite)
    (objectIndependent : ∀ x, discerns x → judges x → hasKeyOfHeaven x)
    : hasKeyOfHeaven levite := objectIndependent levite priestlyActs.1 priestlyActs.2

/-- ST Suppl. 19.1. Spiritual and royal power (objection 3). -/
theorem distinction_from_royal_power_yields_spiritual_power_but_a_key_needs_a_further_classification
    (E : Type)
    (priest : E)
    (temporal spiritual hasKey : E → Prop)
    (division : temporal priest ∨ spiritual priest)
    (distinctFromRoyal : ¬ temporal priest)
    (identification : ∀ x, spiritual x → hasKey x)
    : spiritual priest ∧ hasKey priest := let hs := division.resolve_left distinctFromRoyal; ⟨hs, identification priest hs⟩

/-- ST Suppl. 19.1. The Passion as the temporal boundary (contrary argument 1). -/
theorem inability_to_open_the_kingdom_before_the_passion_excludes_the_key_defined_by_that_opening
    (E : Type)
    (earlierPriest : E)
    (canOpenHeaven bearsHeavenlyKey : E → Prop)
    (historicalLimit : ¬ canOpenHeaven earlierPriest)
    (properFunction : ∀ x, bearsHeavenlyKey x → canOpenHeaven x)
    : ¬ bearsHeavenlyKey earlierPriest := fun h => historicalLimit (properFunction earlierPriest h)

/-- ST Suppl. 19.1. Grace and the legal rites (contrary argument 2). -/
theorem a_rite_that_does_not_confer_grace_cannot_open_heaven_by_conferring_it
    (E : Type)
    (formerRite : E)
    (confersGrace opensHeaven : E → Prop)
    (limit : ¬ confersGrace formerRite)
    (requiresGrace : ∀ x, opensHeaven x → confersGrace x)
    : ¬ opensHeaven formerRite := fun h => limit (requiresGrace formerRite h)

/-- ST Suppl. 19.1. The earthly tabernacle (reply 1). -/
theorem earthly_tabernacle_access_can_belong_to_a_priest_whose_order_does_not_introduce_into_heaven
    (E : Type)
    (levite : E)
    (opensTabernacle introducesIntoHeaven hasHeavenlyKey : E → Prop)
    (earthly : opensTabernacle levite)
    (restricted : ¬ introducesIntoHeaven levite)
    (properOrder : ∀ x, hasHeavenlyKey x → introducesIntoHeaven x)
    : opensTabernacle levite ∧ ¬ hasHeavenlyKey levite := ⟨earthly, fun h => restricted (properOrder levite h)⟩

/-- ST Suppl. 19.1. The figure and its referent (reply 2). -/
theorem discerning_admission_to_a_figure_does_not_entail_judicial_admission_to_its_referent
    (E F : Type)
    (judge : E)
    (figure reality : F)
    (judgesAdmission : E → F → Prop)
    (earthlyCase : judgesAdmission judge figure)
    (restricted : ¬ judgesAdmission judge reality)
    : figure ≠ reality := fun h => restricted (h ▸ earthlyCase)

/-- ST Suppl. 19.1. Legal purification (reply 3). -/
theorem removing_ritual_irregularity_need_not_remove_the_fault_of_the_person_admitted
    (E F : Type)
    (rite : E)
    (candidate : F)
    (removesIrregularity removesFault : E → F → Prop)
    (legalPurification : removesIrregularity rite candidate)
    (moralLimit : ¬ removesFault rite candidate)
    : ¬ (∀ r x, removesIrregularity r x → removesFault r x) := fun h => moralLimit (h rite candidate legalPurification)

/-- ST Suppl. 19.2. The character of order (objection 1). -/
theorem lack_of_an_impressed_character_excludes_christ_only_if_every_key_is_derived
    (E : Type)
    (christ : E)
    (bearsCharacter hasKey : E → Prop)
    (noImpression : ¬ bearsCharacter christ)
    (universalDependence : ∀ x, hasKey x → bearsCharacter x)
    : ¬ hasKey christ := fun h => noImpression (universalDependence christ h)

/-- ST Suppl. 19.2. Does a principal agent need its instrument? (objection 2). -/
theorem independence_from_sacramental_instruments_excludes_a_need_for_an_instrumental_key
    (E : Type)
    (christ : E)
    (canActWithoutSacraments needsSacramentalKey : E → Prop)
    (excellence : canActWithoutSacraments christ)
    (definitionOfNeed : ∀ x, needsSacramentalKey x → ¬ canActWithoutSacraments x)
    : ¬ needsSacramentalKey christ := fun h => definitionOfNeed christ h excellence

/-- ST Suppl. 19.2. The key of David (contrary argument 1). -/
theorem the_key_of_david_supplies_a_christological_instance_of_holding_a_key
    (E : Type)
    (christ : E)
    (bearsDavidsKey bearsKey : E → Prop)
    (apocalypse : bearsDavidsKey christ)
    (title : ∀ x, bearsDavidsKey x → bearsKey x)
    : ∃ x, bearsKey x := ⟨christ, title christ apocalypse⟩

/-- ST Suppl. 19.2. An impressed likeness and its source (reply 1). -/
theorem derivation_from_christ_distinguishes_a_ministers_character_from_the_principal_power_in_christ
    (E : Type)
    (christ minister : E)
    (receivedFromChrist : E → Prop)
    (character : receivedFromChrist minister)
    (principal : ¬ receivedFromChrist christ)
    : minister ≠ christ := fun h => principal (h ▸ character)

/-- ST Suppl. 19.2. The principle of the sacramental key (reply 2). -/
theorem being_the_source_of_a_sacramental_key_does_not_require_holding_another_instrumental_key
    (E : Type)
    (christ : E)
    (sourceOfSacramentalKey hasInstrumentalKey : E → Prop)
    (principle : sourceOfSacramentalKey christ)
    (distinction : ¬ hasInstrumentalKey christ)
    : ¬ (∀ x, sourceOfSacramentalKey x → hasInstrumentalKey x) := fun h => distinction (h christ principle)

/-- ST Suppl. 19.3. The office of the doorkeeper (objection 1). -/
theorem a_doorkeeper_fits_the_wording_of_reception_and_exclusion_while_falling_outside_priestly_order
    (E : Type)
    (porter : E)
    (admits excludes holdsPriestlyOrder : E → Prop)
    (duties : admits porter ∧ excludes porter)
    (minorOffice : ¬ holdsPriestlyOrder porter)
    : ¬ (∀ x, admits x → excludes x → holdsPriestlyOrder x) := fun h => minorOffice (h porter duties.1 duties.2)

/-- ST Suppl. 19.3. The anointing of a king (objection 2). -/
theorem royal_anointing_is_a_counterexample_to_an_unqualified_inference_from_anointing_to_priesthood
    (E : Type)
    (king : E)
    (anointed governsFaithful priest : E → Prop)
    (kingship : anointed king ∧ governsFaithful king)
    (layOffice : ¬ priest king)
    : ¬ (∀ x, anointed x → governsFaithful x → priest x) := fun h => layOffice (h king kingship.1 kingship.2)

/-- ST Suppl. 19.3. Excommunication by a chapter (objection 3). -/
theorem a_chapter_can_supply_a_collective_subject_of_excommunication
    (E : Type)
    (cathedralChapter : E)
    (collective canExcommunicate individualPriest : E → Prop)
    (corporate : collective cathedralChapter)
    (jurisdiction : canExcommunicate cathedralChapter)
    (noIndividualOrder : ¬ individualPriest cathedralChapter)
    : ∃ x, collective x ∧ canExcommunicate x ∧ ¬ individualPriest x := ⟨cathedralChapter, corporate, jurisdiction, noIndividualOrder⟩

/-- ST Suppl. 19.3. The office of an abbess (objection 4). -/
theorem the_abbess_case_distinguishes_exercise_of_correction_from_priestly_order
    (E : Type)
    (abbess : E)
    (correctsReligious holdsPriestlyOrder : E → Prop)
    (convent : correctsReligious abbess)
    (historicalPremise : ¬ holdsPriestlyOrder abbess)
    : ¬ (∀ x, correctsReligious x → holdsPriestlyOrder x) := fun h => historicalPremise (h abbess convent)

/-- ST Suppl. 19.3. The right Ambrose reserves to priests (contrary argument 1). -/
theorem the_ambrosian_reservation_applies_to_one_sense_of_binding_and_loosening
    (E : Type)
    (minister : E)
    (sacramentallyBindsAndLooses priest : E → Prop)
    (exercise : sacramentallyBindsAndLooses minister)
    (ambrose : ∀ x, sacramentallyBindsAndLooses x → priest x)
    : priest minister := ambrose minister exercise

/-- ST Suppl. 19.3. Appointment on behalf of the people (contrary argument 2). -/
theorem the_mediation_of_the_priesthood_applies_to_the_keys_under_the_hebrews_reading
    (E : Type)
    (minister : E)
    (holdsSacramentalKey priestlyMediator appointedToOffer : E → Prop)
    (keys : holdsSacramentalKey minister)
    (office : ∀ x, holdsSacramentalKey x → priestlyMediator x)
    (hebrews : ∀ x, priestlyMediator x → appointedToOffer x)
    : appointedToOffer minister := hebrews minister (office minister keys)

/-- ST Suppl. 19.3. Carrying out another’s judgment (reply 1). -/
theorem executing_a_priests_judgment_can_secure_admission_without_independent_judicial_authority
    (E F : Type)
    (porter priest : E)
    (caseAtDoor : F)
    (executesJudgmentOf : E → E → F → Prop)
    (independentlyJudges : E → F → Prop)
    (execution : executesJudgmentOf porter priest caseAtDoor)
    (subordinate : ¬ independentlyJudges porter caseAtDoor)
    : ¬ (∀ x y c, executesJudgmentOf x y c → independentlyJudges x c) := fun h => subordinate (h porter priest caseAtDoor execution)

/-- ST Suppl. 19.3. The meaning of royal anointing (reply 2). -/
theorem a_divinely_derived_temporal_authority_can_exist_without_sacramental_order
    (E : Type)
    (king : E)
    (authorityFromGod temporal spiritualOrder : E → Prop)
    (romans : authorityFromGod king)
    (royal : temporal king)
    (noOrdination : ¬ spiritualOrder king)
    : ∃ x, authorityFromGod x ∧ temporal x ∧ ¬ spiritualOrder x := ⟨king, romans, royal, noOrdination⟩

/-- ST Suppl. 19.3. A single or collective judiciary (reply 3). -/
theorem a_collegial_jurisdiction_is_compatible_with_absence_of_collective_ordination
    (E : Type)
    (cathedralChapter : E)
    (holdsExternalJurisdiction collectivelyOrdained canExcommunicate : E → Prop)
    (corporateRight : holdsExternalJurisdiction cathedralChapter)
    (ordinaryOrder : ¬ collectivelyOrdained cathedralChapter)
    (judicialAct : ∀ x, holdsExternalJurisdiction x → canExcommunicate x)
    : canExcommunicate cathedralChapter ∧ ¬ collectivelyOrdained cathedralChapter := ⟨judicialAct cathedralChapter corporateRight, ordinaryOrder⟩

/-- ST Suppl. 19.3. Commissioned correction in a convent (reply 4). -/
theorem a_delegated_use_of_correction_can_be_distinguished_from_the_titles_excluded_by_the_medieval_reply
    (E : Type)
    (abbess : E)
    (commissionedToCorrect holdsOrder holdsJurisdiction : E → Prop)
    (delegation : commissionedToCorrect abbess)
    (historicalRule : ¬ holdsOrder abbess ∧ ¬ holdsJurisdiction abbess)
    : ¬ (∀ x, commissionedToCorrect x → holdsOrder x ∨ holdsJurisdiction x) := fun h => (h abbess delegation).elim historicalRule.1 historicalRule.2

end Aquinas.Supplement
