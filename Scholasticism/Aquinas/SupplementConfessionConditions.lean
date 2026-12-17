import Scholasticism.Aquinas.SupplementConfessionNecessity

namespace Aquinas.Supplement

/-- ST Suppl. 6.4. The saying about recognizing fault (objection 1). -/
theorem a_literal_reading_of_recognizing_fault_where_there_is_none_would_allow_an_uncommitted_act_to_be_avowed
    (E : Type)
    (deed : E)
    (committed mayAvowAsFault : E → Prop)
    (notDone : ¬ committed deed)
    (gregoryReadLiterally : mayAvowAsFault deed)
    : ∃ x, ¬ committed x ∧ mayAvowAsFault x := ⟨deed, notDone, gregoryReadLiterally⟩

/-- ST Suppl. 6.4. Humility in judging one’s condition (objection 2). -/
theorem a_comparison_of_oneself_with_another_does_not_establish_commission_of_a_specifically_worse_act_without_a_bridge
    (E : Type)
    (person : E)
    (humblyJudgesSelfWorse believesWorseDeed mayReportWorseDeed : E → Prop)
    (humility : humblyJudgesSelfWorse person)
    (transfer : ∀ x, humblyJudgesSelfWorse x → believesWorseDeed x)
    (sincerity : ∀ x, believesWorseDeed x → mayReportWorseDeed x)
    : mayReportWorseDeed person := sincerity person (transfer person humility)

/-- ST Suppl. 6.4. Doubt concerning gravity (objection 3). -/
theorem prudential_disclosure_of_a_doubt_would_be_an_assertion_of_gravity_only_if_the_modes_of_speech_were_identical
    (E : Type)
    (doubtfulDeed : E)
    (discloseWhileDoubting assertAsMortal : E → Prop)
    (caution : discloseWhileDoubting doubtfulDeed)
    (proposedIdentity : ∀ x, discloseWhileDoubting x → assertAsMortal x)
    : assertAsMortal doubtfulDeed := proposedIdentity doubtfulDeed caution

/-- ST Suppl. 6.4. Satisfaction for another (objection 4). -/
theorem the_inference_from_vicarious_satisfaction_needs_the_same_personal_reference_in_statement_and_payment
    (E : Type)
    (alienFault : E)
    (maySatisfyFor mayAvowAsOwn : E → Prop)
    (satisfaction : maySatisfyFor alienFault)
    (transfer : ∀ x, maySatisfyFor x → mayAvowAsOwn x)
    : mayAvowAsOwn alienFault := transfer alienFault satisfaction

/-- ST Suppl. 6.4. The prohibition of lying (contrary argument 1). -/
theorem knowingly_avowing_an_uncommitted_act_would_conflict_with_truthful_confession
    (E : Type)
    (statement : E)
    (knowinglyFalse mayUtterInConfession : E → Prop)
    (falseAvowal : knowinglyFalse statement)
    (veracity : ∀ x, mayUtterInConfession x → ¬ knowinglyFalse x)
    : ¬ mayUtterInConfession statement := fun h => veracity statement h falseAvowal

/-- ST Suppl. 6.4. Conscience as witness (contrary argument 2). -/
theorem an_accusation_unsupported_by_the_relevant_witness_fails_the_proposed_judicial_standard
    (E : Type)
    (charge : E)
    (conscienceAttests mayAccuse : E → Prop)
    (noWitness : ¬ conscienceAttests charge)
    (forumRule : ∀ x, mayAccuse x → conscienceAttests x)
    : ¬ mayAccuse charge := fun h => noWitness (forumRule charge h)

/-- ST Suppl. 6.4. The substance of an act and its conditions (reply 1). -/
theorem admitting_fear_about_the_motive_of_an_actual_deed_is_not_avowing_a_nonexistent_deed
    (E : Type)
    (actual invented : E)
    (committed fearsHiddenFault : E → Prop)
    (performance : committed actual)
    (fear : fearsHiddenFault actual)
    (invention : ¬ committed invented)
    : fearsHiddenFault actual ∧ actual ≠ invented := ⟨fear, fun h => invention (h ▸ performance)⟩

/-- ST Suppl. 6.4. What the humble person fears (reply 2). -/
theorem fear_of_pride_in_a_good_seeming_act_need_not_involve_judging_it_worse_in_kind
    (E : Type)
    (act : E)
    (fearsPride believesWorseInKind : E → Prop)
    (humility : fearsPride act)
    (genericComparison : ¬ believesWorseInKind act)
    : ¬ (∀ x, fearsPride x → believesWorseInKind x) := fun h => genericComparison (h act humility)

/-- ST Suppl. 6.4. Speaking with the doubt one actually has (reply 3). -/
theorem truthful_disclosure_can_include_uncertainty_without_asserting_the_disputed_classification
    (E : Type)
    (act : E)
    (mustDisclose doubtsGravity mayAssertCertain : E → Prop)
    (risk : mustDisclose act)
    (uncertainty : doubtsGravity act)
    (sincerity : ∀ x, doubtsGravity x → ¬ mayAssertCertain x)
    : mustDisclose act ∧ ¬ mayAssertCertain act := ⟨risk, sincerity act uncertainty⟩

/-- ST Suppl. 6.4. Satisfaction, false assertion and sincere error (reply 4). -/
theorem a_sincere_mistake_fails_the_condition_of_speaking_against_ones_belief
    (E : Type)
    (deed : E)
    (occurred believesOccurred knowinglyMisreports : E → Prop)
    (factualError : ¬ occurred deed)
    (sincereBelief : believesOccurred deed)
    (dishonesty : ∀ x, knowinglyMisreports x → ¬ believesOccurred x)
    : ¬ occurred deed ∧ ¬ knowinglyMisreports deed := ⟨factualError, fun h => dishonesty deed h sincereBelief⟩

/-- ST Suppl. 6.5. Does every delay show contempt? (objection 1). -/
theorem hugh_of_saint_victors_warning_entails_immediacy_only_if_every_delay_without_necessity_is_contempt
    (E : Type)
    (occasion : E)
    (delayed outOfNecessity contemptuous : E → Prop)
    (delay : delayed occasion)
    (available : ¬ outOfNecessity occasion)
    (extendedWarning : ∀ t, delayed t → ¬ outOfNecessity t → contemptuous t)
    : contemptuous occasion := extendedWarning occasion delay available

/-- ST Suppl. 6.5. Delay in seeking a physician (objection 2). -/
theorem the_urgency_of_medical_care_transfers_only_if_the_comparison_case_is_itself_urgent
    (E : Type)
    (caseOfIllness : E)
    (bodilyRemedyUrgent spiritualRemedyUrgent : E → Prop)
    (supposedUrgency : bodilyRemedyUrgent caseOfIllness)
    (greaterConcern : ∀ x, bodilyRemedyUrgent x → spiritualRemedyUrgent x)
    : spiritualRemedyUrgent caseOfIllness := greaterConcern caseOfIllness supposedUrgency

/-- ST Suppl. 6.5. A debt without a deadline (objection 3). -/
theorem an_unqualified_rule_for_undated_debts_would_make_an_affirmative_obligation_due_immediately
    (E : Type)
    (confession : E)
    (owedWithoutDate dueImmediately : E → Prop)
    (undated : owedWithoutDate confession)
    (debtAnalogy : ∀ d, owedWithoutDate d → dueImmediately d)
    : dueImmediately confession := debtAnalogy confession undated

/-- ST Suppl. 6.5. The common appointed time (contrary argument 1). -/
theorem the_precept_fixing_an_occasion_does_not_by_itself_fix_every_earlier_occasion
    (confessionDate communionDate earlier : Nat)
    (singleDate : confessionDate = communionDate)
    (beforehand : earlier < communionDate)
    : earlier < confessionDate := by simpa [singleDate] using beforehand

/-- ST Suppl. 6.5. The multiplication of omissions (contrary argument 2). -/
theorem assigning_a_new_grave_omission_to_every_opportunity_multiplies_omissions_during_one_delay
    (E : Type)
    (first second : E)
    (opportunity : E → Prop)
    (omissionAt : E → Nat)
    (opportunityOne : opportunity first)
    (opportunityTwo : opportunity second)
    (distinct : first ≠ second)
    (individualized : ∀ x y, opportunity x → opportunity y → omissionAt x = omissionAt y → x = y)
    : omissionAt first ≠ omissionAt second := fun h => distinct (individualized first second opportunityOne opportunityTwo h)

/-- ST Suppl. 6.5. The context of Hugh’s saying (reply 1). -/
theorem a_statement_about_dying_without_the_sacrament_does_not_encompass_every_earlier_delay
    (E : Type)
    (earlier : E)
    (diesWithoutSacrament coveredByHugh : E → Prop)
    (stillHasTime : ¬ diesWithoutSacrament earlier)
    (context : ∀ x, coveredByHugh x → diesWithoutSacrament x)
    : ¬ coveredByHugh earlier := fun h => stillHasTime (context earlier h)

/-- ST Suppl. 6.5. The condition of medical urgency (reply 2). -/
theorem availability_of_a_physician_is_distinct_from_present_necessity_of_intervention
    (E : Type)
    (occasion : E)
    (physicianAvailable treatmentUrgent immediateDuty : E → Prop)
    (availability : physicianAvailable occasion)
    (noPresentNeed : ¬ treatmentUrgent occasion)
    (urgencyRule : ∀ x, immediateDuty x → treatmentUrgent x)
    : physicianAvailable occasion ∧ ¬ immediateDuty occasion := ⟨availability, fun h => noPresentNeed (urgencyRule occasion h)⟩

/-- ST Suppl. 6.5. Always binding and due at every moment (reply 3). -/
theorem a_binding_affirmative_precept_can_have_particular_occasions_for_performance
    (E : Type)
    (ordinary : E)
    (obligationInForce dueAtThisMoment : E → Prop)
    (standingPrecept : obligationInForce ordinary)
    (betweenOccasions : ¬ dueAtThisMoment ordinary)
    : ¬ (∀ t, obligationInForce t → dueAtThisMoment t) := fun h => betweenOccasions (h ordinary standingPrecept)

/-- ST Suppl. 6.6. Positive law and dispensation (objection 1). -/
theorem the_generalization_from_positive_law_ignores_a_distinction_of_legislative_source
    (E : Type)
    (confession : E)
    (positiveLaw dispensableByPrelate : E → Prop)
    (statute : positiveLaw confession)
    (proposedGeneralization : ∀ x, positiveLaw x → dispensableByPrelate x)
    : dispensableByPrelate confession := proposedGeneralization confession statute

/-- ST Suppl. 6.6. James as promulgator (objection 2). -/
theorem the_argument_from_james_requires_identifying_an_apostolic_promulgator_with_the_instituting_author
    (E : Type)
    (confession : E)
    (apostolicallyPromulgated humanlyInstituted admitsHumanDispensation : E → Prop)
    (james : apostolicallyPromulgated confession)
    (identification : ∀ x, apostolicallyPromulgated x → humanlyInstituted x)
    (jurisdiction : ∀ x, humanlyInstituted x → admitsHumanDispensation x)
    : admitsHumanDispensation confession := jurisdiction confession (identification confession james)

/-- ST Suppl. 6.6. A limit shared with baptism (contrary argument 1). -/
theorem the_parallel_with_baptism_uses_the_necessity_of_a_sacrament_as_a_limit_on_dispensing_power
    (E : Type)
    (baptism confession : E)
    (indispensableSacramentalOrder dispensable : E → Prop)
    (parallelA : indispensableSacramentalOrder baptism)
    (parallelB : indispensableSacramentalOrder confession)
    (limit : ∀ x, indispensableSacramentalOrder x → ¬ dispensable x)
    : ¬ dispensable baptism ∧ ¬ dispensable confession := ⟨limit baptism parallelA, limit confession parallelB⟩

/-- ST Suppl. 6.6. The authority of divine positive law (reply 1). -/
theorem positive_divine_law_can_share_the_binding_force_attributed_to_natural_law
    (E : Type)
    (prescription : E)
    (divinePositive beyondEcclesialDispensation : E → Prop)
    (sourceOfLaw : divinePositive prescription)
    (bindingForce : ∀ x, divinePositive x → beyondEcclesialDispensation x)
    : ∃ x, divinePositive x ∧ beyondEcclesialDispensation x := ⟨prescription, sourceOfLaw, bindingForce prescription sourceOfLaw⟩

/-- ST Suppl. 6.6. Promulgation, institution and prefiguration (reply 2). -/
theorem human_promulgation_and_divine_institution_can_belong_to_one_precept
    (E : Type)
    (precept : E)
    (promulgatedByJames divinelyInstituted firstInstitutedByJames : E → Prop)
    (apostolicWitness : promulgatedByJames precept)
    (institution : divinelyInstituted precept)
    (originalSource : ∀ x, divinelyInstituted x → ¬ firstInstitutedByJames x)
    : promulgatedByJames precept ∧ ¬ firstInstitutedByJames precept := ⟨apostolicWitness, originalSource precept institution⟩

end Aquinas.Supplement
