import Scholasticism.Aquinas.SupplementGlorifiedBody

namespace Aquinas.Supplement

/-- ST Suppl. 87.1. Conscience as witness. -/
theorem a_conscientious_witness_requires_the_relevant_deed_to_be_available_to_memory
    (E F : Type)
    (person : E)
    (deed : F)
    (triedFor conscienceWitness remembers : E → F → Prop)
    (caseAtIssue : triedFor person deed)
    (tribunal : ∀ x y, triedFor x y → conscienceWitness x y)
    (recollection : ∀ x y, conscienceWitness x y → remembers x y)
    : remembers person deed := recollection person deed (tribunal person deed caseAtIssue)

/-- ST Suppl. 87.2. Public justice and forgiven faults. -/
theorem manifesting_a_conversion_can_require_manifesting_its_antecedent_fault
    (E : Type)
    (caseOfRepentance : E)
    (repentanceFullyKnown antecedentFaultKnown publicMercyManifest : E → Prop)
    (mercy : publicMercyManifest caseOfRepentance)
    (first : ∀ x, publicMercyManifest x → repentanceFullyKnown x)
    (intelligibility : ∀ x, repentanceFullyKnown x → antecedentFaultKnown x)
    : antecedentFaultKnown caseOfRepentance := intelligibility caseOfRepentance (first caseOfRepentance mercy)

/-- ST Suppl. 87.3. Simultaneous and rapid successive knowledge. -/
theorem knowledge_of_every_deed_does_not_logically_require_one_shared_instant
    (E F : Type)
    (first second : E)
    (timeOfReview : E → F)
    (reviewed : E → Prop)
    (completeReview : ∀ x, reviewed x)
    (succession : timeOfReview first ≠ timeOfReview second)
    : (∀ x, reviewed x) ∧ ¬ (∀ x y, timeOfReview x = timeOfReview y) := ⟨completeReview, fun h => succession (h first second)⟩

/-- ST Suppl. 88.1. Particular and common judgment. -/
theorem a_particular_judgment_and_a_universal_judgment_have_different_objects
    (E : Type)
    (individual whole : E)
    (particularEnd finalCommonOrder objectOfJudgment : E → Prop)
    (first : particularEnd individual)
    (second : finalCommonOrder whole)
    (ends : ∀ x, particularEnd x ∨ finalCommonOrder x → objectOfJudgment x)
    : objectOfJudgment individual ∧ objectOfJudgment whole := ⟨ends individual (Or.inl first), ends whole (Or.inr second)⟩

/-- ST Suppl. 88.2. How the pronouncement is understood. -/
theorem a_mentally_conveyed_sentence_need_not_consume_the_time_of_vocal_reading
    (E : Type)
    (sentence : E)
    (conveyedMentally requiresVocalReading : E → Prop)
    (judgmentMode : conveyedMentally sentence)
    (mentalMode : ∀ x, conveyedMentally x → ¬ requiresVocalReading x)
    : ¬ requiresVocalReading sentence := mentalMode sentence judgmentMode

/-- ST Suppl. 88.3. Why the time of judgment is hidden. -/
theorem a_moment_reserved_to_divine_power_need_not_be_knowable_from_natural_causes
    (E : Type)
    (event : E)
    (reservedToDivinePower fixedByCreatedCause naturallyPredictable : E → Prop)
    (judgmentTime : reservedToDivinePower event)
    (reserved : ∀ x, reservedToDivinePower x → ¬ fixedByCreatedCause x)
    (inference : ∀ x, naturallyPredictable x → fixedByCreatedCause x)
    : ¬ naturallyPredictable event := fun h => reserved event judgmentTime (inference event h)

/-- ST Suppl. 88.4. The location of judgment. -/
theorem a_probable_location_is_distinct_from_a_certain_location
    (E : Type)
    (mount : E)
    (textuallySuggested certainlyEstablished : E → Prop)
    (conjecture : textuallySuggested mount)
    (uncertainty : ¬ certainlyEstablished mount)
    : ¬ (∀ x, textuallySuggested x → certainlyEstablished x) := fun h => uncertainty (h mount conjecture)

/-- ST Suppl. 89.1. Senses of judging. -/
theorem approval_of_a_sentence_can_be_attributed_without_principal_authority
    (E : Type)
    (assessor : E)
    (approves joinsJudgment principalJudge : E → Prop)
    (agreement : approves assessor)
    (participation : ∀ x, approves x → joinsJudgment x)
    (authority : ¬ principalJudge assessor)
    : joinsJudgment assessor ∧ ¬ principalJudge assessor := ⟨participation assessor agreement, authority⟩

/-- ST Suppl. 89.2. The promise to those who leave everything. -/
theorem poverty_without_discipleship_does_not_meet_the_stated_promise
    (E : Type)
    (poorPerson : E)
    (poor followsChrist promisedSeat : E → Prop)
    (poverty : poor poorPerson)
    (lacksDiscipleship : ¬ followsChrist poorPerson)
    (promise : ∀ x, promisedSeat x → followsChrist x)
    : poor poorPerson ∧ ¬ promisedSeat poorPerson := ⟨poverty, fun h => lacksDiscipleship (promise poorPerson h)⟩

/-- ST Suppl. 89.3. Angels and visible assessors. -/
theorem angelic_approval_is_distinct_from_the_human_office_of_visible_assessor
    (E : Type)
    (angel : E)
    (visibleHumanForm assessor approves : E → Prop)
    (spiritual : ¬ visibleHumanForm angel)
    (office : ∀ x, assessor x → visibleHumanForm x)
    (assent : approves angel)
    : approves angel ∧ ¬ assessor angel := ⟨assent, fun h => spiritual (office angel h)⟩

/-- ST Suppl. 89.4. The competing accounts of demonic ministry. -/
theorem the_office_of_punishing_would_not_entail_immunity_from_penalty
    (E : Type)
    (demon : E)
    (administersPenalty suffersPenalty : E → Prop)
    (oneOpinion : administersPenalty demon)
    (sharedMisery : suffersPenalty demon)
    : ¬ (∀ x, administersPenalty x → ¬ suffersPenalty x) := fun h => h demon oneOpinion sharedMisery

/-- ST Suppl. 89.5. The universality of the assembly. -/
theorem a_universal_manifestation_includes_witnesses_who_did_not_believe
    (E : Type)
    (unbeliever : E)
    (human believes seesExaltation : E → Prop)
    (person : human unbeliever)
    (unbelief : ¬ believes unbeliever)
    (assembly : ∀ x, human x → seesExaltation x)
    : seesExaltation unbeliever ∧ ¬ believes unbeliever := ⟨assembly unbeliever person, unbelief⟩

/-- ST Suppl. 89.6. Examination and award among the saved. -/
theorem a_discussion_of_mixed_deeds_can_end_in_salvation
    (E : Type)
    (faithful : E)
    (mixedRecord examination receivesSalvation : E → Prop)
    (mixed : mixedRecord faithful)
    (inquiry : ∀ x, mixedRecord x → examination x)
    (outcome : receivesSalvation faithful)
    : examination faithful ∧ receivesSalvation faithful := ⟨inquiry faithful mixed, outcome⟩

/-- ST Suppl. 89.7. Examination and award among the condemned. -/
theorem a_sentence_of_retribution_and_a_discussion_of_merits_are_distinct
    (E : Type)
    (caseOfSentence : E)
    (receivesSentence meritsDiscussed : E → Prop)
    (sentence : receivesSentence caseOfSentence)
    (absentInquiry : ¬ meritsDiscussed caseOfSentence)
    : ¬ (∀ x, receivesSentence x → meritsDiscussed x) := fun h => absentInquiry (h caseOfSentence sentence)

/-- ST Suppl. 89.8. Whose deeds are judged. -/
theorem an_angelic_relation_to_human_deeds_gives_only_indirect_relevance
    (E : Type)
    (angel : E)
    (associatedWithHumanAction indirectlyConcerned examinedPersonally : E → Prop)
    (ministry : associatedWithHumanAction angel)
    (effects : ∀ x, associatedWithHumanAction x → indirectlyConcerned x)
    (settled : ¬ examinedPersonally angel)
    : indirectlyConcerned angel ∧ ¬ examinedPersonally angel := ⟨effects angel ministry, settled⟩

/-- ST Suppl. 90.1. The basis of Christ’s judicial authority. -/
theorem the_domain_of_judicial_authority_follows_the_grant_of_dominion
    (E : Type)
    (christ creature : E)
    (hasDominion judges : E → E → Prop)
    (grant : hasDominion christ creature)
    (office : ∀ x y, hasDominion x y → judges x y)
    : judges christ creature := office christ creature grant

/-- ST Suppl. 90.2. The glorious form of the judge. -/
theorem the_two_advents_have_distinct_visible_conditions
    (E : Type)
    (first second : E)
    (mediatesBySuffering executesJustice humbled glorified : E → Prop)
    (passion : mediatesBySuffering first)
    (judgmentDay : executesJustice second)
    (fittingness : ∀ x, mediatesBySuffering x → humbled x)
    (manifestation : ∀ x, executesJustice x → glorified x)
    : humbled first ∧ glorified second := ⟨fittingness first passion, manifestation second judgmentDay⟩

/-- ST Suppl. 90.3. The human appearance and the divine essence. -/
theorem absence_of_joy_excludes_a_vision_of_goodness_itself_under_this_principle
    (E : Type)
    (observer : E)
    (seesDivineEssence rejoices : E → Prop)
    (loss : ¬ rejoices observer)
    (goodness : ∀ x, seesDivineEssence x → rejoices x)
    : ¬ seesDivineEssence observer := fun h => loss (goodness observer h)

/-- ST Suppl. 91.1. The object of cosmic renewal. -/
theorem renewal_can_add_glory_without_changing_a_things_species
    (E F : Type)
    (worldBefore worldAfter : E)
    (kind : E → F)
    (renewed : E → Prop)
    (sameNature : kind worldBefore = kind worldAfter)
    (enhancement : renewed worldAfter)
    : renewed worldAfter ∧ kind worldAfter = kind worldBefore := ⟨enhancement, sameNature.symm⟩

/-- ST Suppl. 91.2. The final resting of the heavens. -/
theorem the_cessation_of_a_service_can_remove_the_reason_for_heavenly_motion
    (E : Type)
    (cosmos : E)
    (requiresGeneration requiresHeavenlyMotion : E → Prop)
    (glorification : ¬ requiresGeneration cosmos)
    (teleology : ∀ x, requiresHeavenlyMotion x → requiresGeneration x)
    : ¬ requiresHeavenlyMotion cosmos := fun h => glorification (teleology cosmos h)

/-- ST Suppl. 91.3. The brightness of the renewed heavens. -/
theorem knowing_the_kind_of_improvement_does_not_fix_its_measure
    (E : Type)
    (renewal : E)
    (increasedBrightness measureRevealed : E → Prop)
    (light : increasedBrightness renewal)
    (reserve : ¬ measureRevealed renewal)
    : ¬ (∀ x, increasedBrightness x → measureRevealed x) := fun h => reserve (h renewal light)

/-- ST Suppl. 91.4. Elements and their ways of receiving light. -/
theorem a_shared_illumination_can_have_different_modes_of_reception
    (E F : Type)
    (earth water : E)
    (modeOf : E → F)
    (illumined : E → Prop)
    (first : illumined earth)
    (second : illumined water)
    (diversity : modeOf earth ≠ modeOf water)
    : illumined earth ∧ illumined water ∧ modeOf earth ≠ modeOf water := ⟨first, second, diversity⟩

/-- ST Suppl. 91.5. The source’s selection of what endures. -/
theorem excluding_what_lacks_an_order_to_incorruption_depends_on_a_selection_rule
    (E : Type)
    (mixedBody : E)
    (orderedToIncorruption remainsInRenewedWorld : E → Prop)
    (corruptibility : ¬ orderedToIncorruption mixedBody)
    (selection : ∀ x, remainsInRenewedWorld x → orderedToIncorruption x)
    : ¬ remainsInRenewedWorld mixedBody := fun h => corruptibility (selection mixedBody h)

/-- ST Suppl. 92.1. The intelligible medium of beatific vision. -/
theorem a_created_likeness_cannot_substitute_for_knowledge_of_the_divine_essence_as_such
    (E : Type)
    (intellect : E)
    (reliesOnlyOnCreatedLikeness seesEssence receivesEssenceAsIntelligibleForm : E → Prop)
    (vision : seesEssence intellect)
    (immediate : ∀ x, seesEssence x → receivesEssenceAsIntelligibleForm x)
    (exclusion : ∀ x, receivesEssenceAsIntelligibleForm x → ¬ reliesOnlyOnCreatedLikeness x)
    : ¬ reliesOnlyOnCreatedLikeness intellect := exclusion intellect (immediate intellect vision)

/-- ST Suppl. 92.2. What the bodily eyes see. -/
theorem bodily_vision_of_an_effect_can_mediate_recognition_without_seeing_essence
    (E : Type)
    (witness : E)
    (seesVisibleEffect recognizesDivineGovernance seesEssenceWithEyes : E → Prop)
    (effect : seesVisibleEffect witness)
    (signification : ∀ x, seesVisibleEffect x → recognizesDivineGovernance x)
    (objectLimit : ¬ seesEssenceWithEyes witness)
    : recognizesDivineGovernance witness ∧ ¬ seesEssenceWithEyes witness := ⟨signification witness effect, objectLimit⟩

/-- ST Suppl. 92.3. Actual things and all possible divine effects. -/
theorem the_vision_of_essence_does_not_exhaust_divine_power_for_a_creature
    (E : Type)
    (blessed : E)
    (seesGod comprehendsDivinePower knowsEveryPossible : E → Prop)
    (vision : seesGod blessed)
    (finite : ¬ comprehendsDivinePower blessed)
    (objects : ∀ x, knowsEveryPossible x → comprehendsDivinePower x)
    : seesGod blessed ∧ ¬ knowsEveryPossible blessed := ⟨vision, fun h => finite (objects blessed h)⟩

/-- ST Suppl. 93.1. Extensive and intensive increase in beatitude. -/
theorem bodily_glory_adds_an_object_of_joy_to_the_souls_own_good
    (E : Type)
    (soul body : E)
    (rejoicesIn : E → E → Prop)
    (own : rejoicesIn soul soul)
    (shared : rejoicesIn soul body)
    (distinctSubjects : body ≠ soul)
    : ∃ x, x ≠ soul ∧ rejoicesIn soul x ∧ rejoicesIn soul soul := ⟨body, distinctSubjects, shared, own⟩

/-- ST Suppl. 93.2. Many mansions and one final good. -/
theorem different_degrees_of_attainment_can_have_one_common_end
    (E F : Type)
    (first second : E)
    (endOf : E → F)
    (degree : E → Nat)
    (commonEnd : endOf first = endOf second)
    (rank : degree first < degree second)
    : endOf first = endOf second ∧ degree first ≠ degree second := ⟨commonEnd, Nat.ne_of_lt rank⟩

/-- ST Suppl. 93.3. What distinguishes the mansions. -/
theorem charity_orders_merit_to_the_good_enjoyed_in_glory
    (E : Type)
    (pilgrim : E)
    (hasCharity meritsEnd attainsMansion : E → Prop)
    (charity : hasCharity pilgrim)
    (endRule : ∀ x, hasCharity x → meritsEnd x)
    (recompense : ∀ x, meritsEnd x → attainsMansion x)
    : attainsMansion pilgrim := recompense pilgrim (endRule pilgrim charity)

end Aquinas.Supplement
