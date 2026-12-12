import Scholasticism.Aquinas.SupplementCommunion

namespace Aquinas.Supplement

/-- ST Suppl. 28.1. An end served by public penance. -/
theorem a_public_example_can_encourage_repentance_after_a_public_fault
    (E : Type)
    (penance : E)
    (publiclyRecognized offersExample encouragesHope : E → Prop)
    (visible : publiclyRecognized penance)
    (witness : ∀ p, publiclyRecognized p → offersExample p)
    (encouragement : ∀ p, offersExample p → encouragesHope p)
    : encouragesHope penance := encouragement penance (witness penance visible)

/-- ST Suppl. 28.2. Solemn profession and later repentance. -/
theorem nonrepetition_of_a_profession_leaves_renewed_repentance_possible
    (E : Type)
    (relapsed : E)
    (onceProfessed mayRepeatSolemn mayRepent : E → Prop)
    (first : onceProfessed relapsed)
    (permanence : ∀ x, onceProfessed x → ¬ mayRepeatSolemn x)
    (mercy : mayRepent relapsed)
    : mayRepent relapsed ∧ ¬ mayRepeatSolemn relapsed := ⟨mercy, permanence relapsed first⟩

/-- ST Suppl. 28.3. Public penance without the solemn rite. -/
theorem a_public_pilgrimage_tests_the_converse_of_the_solemnity_rule
    (E : Type)
    (pilgrimage : E)
    (publicRite solemn : E → Prop)
    (openRite : publicRite pilgrimage)
    (simple : ¬ solemn pilgrimage)
    (oneWay : ∀ x, solemn x → publicRite x)
    : (∀ x, solemn x → publicRite x) ∧ ¬ (∀ x, publicRite x → solemn x) := ⟨oneWay, fun converse => simple (converse pilgrimage openRite)⟩

/-- ST Suppl. 29.1. Sacrament and sacramental. -/
theorem a_rite_directed_to_the_principal_healing_is_classed_as_a_sacrament
    (E : Type)
    (anointing : E)
    (reachesHealing ancillary sacrament : E → Prop)
    (james : reachesHealing anointing)
    (independentRite : ¬ ancillary anointing)
    (classification : ∀ r, reachesHealing r → ¬ ancillary r → sacrament r)
    : sacrament anointing := classification anointing james independentRite

/-- ST Suppl. 29.2. One sacrament through several actions. -/
theorem plural_anointings_can_complete_one_sacramental_sign
    (E F : Type)
    (first second : E)
    (rite : F)
    (belongsTo : E → F → Prop)
    (distinctAction : E → E → Prop)
    (completesTogether : E → E → F → Prop)
    (parts : belongsTo first rite ∧ belongsTo second rite)
    (distinct : distinctAction first second)
    (complement : ∀ x y r, belongsTo x r → belongsTo y r → distinctAction x y → completesTogether x y r)
    : completesTogether first second rite := complement first second rite parts.1 parts.2 distinct

/-- ST Suppl. 29.3. Institution and promulgation. -/
theorem apostolic_promulgation_is_consistent_with_institution_by_christ
    (E F : Type)
    (christ apostles : E)
    (oilRite : F)
    (promulgates institutes : E → F → Prop)
    (sacrament : F → Prop)
    (text : promulgates apostles oilRite)
    (kind : sacrament oilRite)
    (lawgiver : ∀ s, sacrament s → institutes christ s)
    : institutes christ oilRite ∧ promulgates apostles oilRite := ⟨lawgiver oilRite kind, text⟩

/-- ST Suppl. 29.4. The rationale given for oil. -/
theorem the_properties_of_oil_fit_the_sign_of_consoling_spiritual_healing
    (E : Type)
    (oil : E)
    (soothing penetrating suitablySignifies : E → Prop)
    (lenitive : soothing oil)
    (inward : penetrating oil)
    (sign : ∀ x, soothing x → penetrating x → suitablySignifies x)
    : suitablySignifies oil := sign oil lenitive inward

/-- ST Suppl. 29.5. Why the matter is blessed. -/
theorem the_natural_property_of_oil_does_not_itself_confer_the_sacramental_effect
    (E : Type)
    (oil : E)
    (ordinaryOil naturalSuffices needsSanctification therapeuticSign : E → Prop)
    (material : ordinaryOil oil)
    (role : therapeuticSign oil)
    (limit : ∀ x, ordinaryOil x → ¬ naturalSuffices x)
    (institution : ∀ x, therapeuticSign x → ¬ naturalSuffices x → needsSanctification x)
    : needsSanctification oil := institution oil role (limit oil material)

/-- ST Suppl. 29.6. Episcopal blessing and priestly use. -/
theorem consecrating_the_matter_and_administering_the_rite_can_be_distinct_offices
    (E F : Type)
    (bishop priest : E)
    (oil : F)
    (consecrates administers : E → F → Prop)
    (higherOrdinaryMinister : E → Prop)
    (blessing : consecrates bishop oil)
    (use : administers priest oil)
    (reserve : ∀ x f, consecrates x f → higherOrdinaryMinister x)
    (ordinaryPriest : ¬ higherOrdinaryMinister priest)
    : consecrates bishop oil ∧ administers priest oil ∧ ¬ consecrates priest oil := ⟨blessing, use, fun h => ordinaryPriest (reserve priest oil h)⟩

/-- ST Suppl. 29.7. The determination supplied by words. -/
theorem an_underdetermined_material_sign_requires_a_determining_form
    (E : Type)
    (oil : E)
    (openToManyMeanings definiteSign hasWords : E → Prop)
    (matter : openToManyMeanings oil)
    (rite : definiteSign oil)
    (determination : ∀ x, openToManyMeanings x → definiteSign x → hasWords x)
    : hasWords oil := determination oil matter rite

/-- ST Suppl. 29.8. The form as prayer. -/
theorem a_petition_can_be_fitting_when_no_unconditional_result_is_pronounced
    (E : Type)
    (anointing : E)
    (entrustedToGod petitions unconditionalResult indicativeForm : E → Prop)
    (commendation : entrustedToGod anointing)
    (address : ∀ r, entrustedToGod r → petitions r)
    (contingency : ¬ unconditionalResult anointing)
    (indicative : ∀ r, indicativeForm r → unconditionalResult r)
    : petitions anointing ∧ ¬ indicativeForm anointing := ⟨address anointing commendation, fun h => contingency (indicative anointing h)⟩

/-- ST Suppl. 29.9. The three terms named by the prayer. -/
theorem the_prayer_names_the_sign_source_and_effect
    (E F : Type)
    (prayer : E)
    (oil mercy remission : F)
    (mentions : E → F → Prop)
    (adequate : E → Prop)
    (sign : mentions prayer oil)
    (cause : mentions prayer mercy)
    (effect : mentions prayer remission)
    (completeness : ∀ p, mentions p oil → mentions p mercy → mentions p remission → adequate p)
    : adequate prayer := completeness prayer sign cause effect

/-- ST Suppl. 30.1. The remnants of sin and the principal effect. -/
theorem the_principal_effect_of_a_medicinal_sign_is_healing_of_weakness
    (E : Type)
    (anointing : E)
    (signifiesRemedy targetsWeakness addressesRemnants : E → Prop)
    (medicine : signifiesRemedy anointing)
    (kind : ∀ r, signifiesRemedy r → targetsWeakness r)
    (residual : ∀ r, targetsWeakness r → addressesRemnants r)
    : addressesRemnants anointing := residual anointing (kind anointing medicine)

/-- ST Suppl. 30.2. The status of bodily restoration in the argument. -/
theorem a_secondary_bodily_effect_is_conditioned_by_the_principal_spiritual_end
    (E : Type)
    (patient : E)
    (restoredBodily furthersSpiritualEnd : E → Prop)
    (secondary : ∀ x, restoredBodily x → furthersSpiritualEnd x)
    (limit : ¬ furthersSpiritualEnd patient)
    : ¬ restoredBodily patient := fun h => limit (secondary patient h)

/-- ST Suppl. 30.3. A remedy and a sacramental character. -/
theorem a_purely_remedial_rite_does_not_imprint_a_character
    (E : Type)
    (anointing : E)
    (deputesToOffice imprintsCharacter : E → Prop)
    (remedy : ¬ deputesToOffice anointing)
    (character : ∀ r, imprintsCharacter r → deputesToOffice r)
    : ¬ imprintsCharacter anointing := fun h => remedy (character anointing h)

/-- ST Suppl. 31.1. A specific exception for baptism. -/
theorem an_exception_for_baptism_does_not_create_a_general_lay_ministry
    (E : Type)
    (person : E)
    (lay mayBaptizeInNecessity ordinaryAnointingMinister : E → Prop)
    (caseMatter : lay person ∧ mayBaptizeInNecessity person)
    (ordinaryOrder : ∀ x, ordinaryAnointingMinister x → ¬ lay x)
    : mayBaptizeInNecessity person ∧ ¬ ordinaryAnointingMinister person := ⟨caseMatter.2, fun h => ordinaryOrder person h caseMatter.1⟩

/-- ST Suppl. 31.2. Deacon and priest in the stated hierarchy. -/
theorem the_dionysian_deacon_has_no_ordinary_illuminative_ministry
    (E : Type)
    (deacon : E)
    (confersAnointing illuminative purgativeOnly : E → Prop)
    (rank : purgativeOnly deacon)
    (distinction : ∀ x, purgativeOnly x → ¬ illuminative x)
    (effect : ∀ x, confersAnointing x → illuminative x)
    : ¬ confersAnointing deacon := fun h => distinction deacon rank (effect deacon h)

/-- ST Suppl. 31.3. The ordinary priestly minister. -/
theorem anointing_does_not_introduce_a_higher_state_reserved_to_bishops
    (E : Type)
    (rite : E)
    (introducesRank reservedToBishop deliverableByPriest : E → Prop)
    (recipient : ¬ introducesRank rite)
    (distinction : ∀ r, reservedToBishop r → introducesRank r)
    (ordinary : ∀ r, ¬ reservedToBishop r → deliverableByPriest r)
    : deliverableByPriest rite := ordinary rite (fun h => recipient (distinction rite h))

/-- ST Suppl. 32.1. Bodily illness as a condition of the sign. -/
theorem the_sign_of_cure_calls_for_a_recipient_to_whom_a_remedy_applies
    (E : Type)
    (healthyPerson : E)
    (needsBodilyRemedy properRecipient : E → Prop)
    (health : ¬ needsBodilyRemedy healthyPerson)
    (fitting : ∀ x, properRecipient x → needsBodilyRemedy x)
    : ¬ properRecipient healthyPerson := fun h => health (fitting healthyPerson h)

/-- ST Suppl. 32.2. Illness and the condition of departure. -/
theorem the_historical_final_remedy_is_ordered_to_a_particular_stage_of_illness
    (E : Type)
    (person : E)
    (ill inDanger atDeparture applicable : E → Prop)
    (illness : ill person)
    (stable : ¬ inDanger person)
    (classification : ∀ x, applicable x → atDeparture x)
    (danger : ∀ x, atDeparture x → inDanger x)
    : ill person ∧ ¬ applicable person := ⟨illness, fun h => stable (danger person (classification person h))⟩

/-- ST Suppl. 32.3. The recipient’s capacity at a given time. -/
theorem a_lucid_interval_changes_the_capacity_to_receive_devoutly
    (E F : Type)
    (person : E)
    (interval : F)
    (recognizes devoutlyReceives eligible : E → F → Prop)
    (recognition : recognizes person interval)
    (devotion : devoutlyReceives person interval)
    (exceptionRule : ∀ x t, recognizes x t → devoutlyReceives x t → eligible x t)
    : eligible person interval := exceptionRule person interval recognition devotion

/-- ST Suppl. 32.4. The case of children as the author frames it. -/
theorem the_articles_requirement_of_actual_devotion_limits_its_case_of_childhood
    (E : Type)
    (child : E)
    (currentlyDevout eligible : E → Prop)
    (supposition : ¬ currentlyDevout child)
    (discipline : ∀ x, eligible x → currentlyDevout x)
    : ¬ eligible child := fun h => supposition (discipline child h)

/-- ST Suppl. 32.5. Selection of the sites of anointing. -/
theorem a_localized_root_of_the_disorder_does_not_require_whole_body_application
    (E : Type)
    (affected unrelated : E)
    (rootSite requiresAnointing : E → Prop)
    (root : rootSite affected)
    (other : ¬ rootSite unrelated)
    (selection : ∀ p, requiresAnointing p ↔ rootSite p)
    : requiresAnointing affected ∧ ¬ requiresAnointing unrelated := ⟨(selection affected).mpr root, fun h => other ((selection unrelated).mp h)⟩

/-- ST Suppl. 32.6. Sensation, appetite and motion in the order of application. -/
theorem the_senses_have_a_prior_role_among_the_principles_of_action
    (E : Type)
    (sensory motive : E)
    (cognitiveRoot secondaryPrinciple universallyAnointed : E → Prop)
    (first : cognitiveRoot sensory)
    (later : secondaryPrinciple motive)
    (useRule : ∀ p, cognitiveRoot p → universallyAnointed p)
    : universallyAnointed sensory ∧ secondaryPrinciple motive := ⟨useRule sensory first, later⟩

/-- ST Suppl. 32.7. A missing member and an inward power. -/
theorem loss_of_a_member_does_not_remove_the_entire_inward_capacity
    (E : Type)
    (patient : E)
    (hasMember retainsPowerInRoot inwardActPossible : E → Prop)
    (absence : ¬ hasMember patient)
    (radical : retainsPowerInRoot patient)
    (inward : ∀ x, retainsPowerInRoot x → inwardActPossible x)
    : ¬ hasMember patient ∧ inwardActPossible patient := ⟨absence, inward patient radical⟩

/-- ST Suppl. 33.1. Repetition and the kind of effect. -/
theorem a_recoverable_lost_effect_allows_repetition_without_denial_of_first_efficacy
    (E : Type)
    (anointing : E)
    (onceEffective effectCanBeLost repeatable : E → Prop)
    (first : onceEffective anointing)
    (loss : effectCanBeLost anointing)
    (renewal : ∀ r, onceEffective r → effectCanBeLost r → repeatable r)
    : onceEffective anointing ∧ repeatable anointing := ⟨first, renewal anointing first loss⟩

/-- ST Suppl. 33.2. Repetition in the same prolonged illness. -/
theorem one_long_illness_can_contain_a_further_episode_of_danger
    (E F : Type)
    (first later : E)
    (illnessAt : E → F)
    (dangerEpisode : E → E)
    (repeatableAt : E → Prop)
    (oneIllness : illnessAt first = illnessAt later)
    (newDanger : dangerEpisode first ≠ dangerEpisode later)
    (renewed : ∀ t, illnessAt first = illnessAt t → dangerEpisode first ≠ dangerEpisode t → repeatableAt t)
    : illnessAt first = illnessAt later ∧ repeatableAt later := ⟨oneIllness, renewed later oneIllness newDanger⟩

end Aquinas.Supplement
