import Scholasticism.Aquinas.SupplementSealAndEvidence

namespace Aquinas.Supplement

/-- ST Suppl. 12.1. Debt and gratuitous merit (objection 1). -/
theorem treating_what_is_due_as_incompatible_with_merit_would_exclude_satisfaction_from_virtuous_acts
    (E : Type)
    (satisfaction : E)
    (owed meritorious actOfVirtue : E → Prop)
    (debt : owed satisfaction)
    (proposedExclusion : ∀ x, owed x → ¬ meritorious x)
    (virtue : ∀ x, actOfVirtue x → meritorious x)
    : ¬ actOfVirtue satisfaction := fun h => proposedExclusion satisfaction debt (virtue satisfaction h)

/-- ST Suppl. 12.1. A penalty suffered unwillingly (objection 2). -/
theorem involuntary_suffering_would_exclude_a_virtuous_act_only_if_the_sufferer_were_the_relevant_agent
    (E : Type)
    (penalty : E)
    (voluntaryForSufferer virtuousExecution : E → Prop)
    (unwilling : ¬ voluntaryForSufferer penalty)
    (identityOfAgents : ∀ x, virtuousExecution x → voluntaryForSufferer x)
    : ¬ virtuousExecution penalty := fun h => unwilling (identityOfAgents penalty h)

/-- ST Suppl. 12.1. Choice and exterior work (objection 3). -/
theorem making_the_exterior_work_primary_in_one_respect_would_exclude_choice_only_under_an_exclusive_reading
    (E : Type)
    (satisfaction : E)
    (exteriorWorkMain chosen : E → Prop)
    (exterior : exteriorWorkMain satisfaction)
    (assumedContrast : ∀ x, exteriorWorkMain x → ¬ chosen x)
    : ¬ chosen satisfaction := assumedContrast satisfaction exterior

/-- ST Suppl. 12.1. Penance as the relevant virtue (contrary argument 1). -/
theorem membership_in_the_acts_of_the_virtue_of_penance_identifies_satisfaction_as_virtuous
    (E F : Type)
    (satisfaction : E)
    (penance : F)
    (actOf : E → F → Prop)
    (virtue : F → Prop)
    (belongs : actOf satisfaction penance)
    (status : virtue penance)
    : ∃ v, virtue v ∧ actOf satisfaction v := ⟨penance, status, belongs⟩

/-- ST Suppl. 12.1. The removal of an opposite (contrary argument 2). -/
theorem the_contrary_to_fault_must_be_a_virtuous_act_under_the_stated_removal_rule
    (E : Type)
    (satisfaction : E)
    (undoesSin virtuous : E → Prop)
    (expiation : undoesSin satisfaction)
    (opposites : ∀ x, undoesSin x → virtuous x)
    : virtuous satisfaction := opposites satisfaction expiation

/-- ST Suppl. 12.1. The work owed and its voluntary performance (reply 1). -/
theorem acting_willingly_can_make_an_owed_performance_eligible_for_merit
    (E : Type)
    (payment : E)
    (owed actsWillingly canMerit : E → Prop)
    (debt : owed payment)
    (consent : actsWillingly payment)
    (voluntariness : ∀ x, actsWillingly x → canMerit x)
    : owed payment ∧ canMerit payment := ⟨debt, voluntariness payment consent⟩

/-- ST Suppl. 12.1. The agent and the patient (reply 2). -/
theorem a_judges_willing_execution_and_a_patients_unwilling_endurance_can_belong_to_the_same_event
    (E F : Type)
    (judge offender : E)
    (event : F)
    (willsPerformance : E → F → Prop)
    (sentence : willsPerformance judge event)
    (resistance : ¬ willsPerformance offender event)
    : judge ≠ offender := fun h => resistance (h ▸ sentence)

/-- ST Suppl. 12.1. Two senses of principal (reply 3). -/
theorem choice_and_an_outward_object_can_be_principal_under_different_descriptions
    (E : Type)
    (satisfaction : E)
    (chosen governingExteriorMeasure : E → Prop)
    (formalVirtue : chosen satisfaction)
    (materialObject : governingExteriorMeasure satisfaction)
    : ∃ x, chosen x ∧ governingExteriorMeasure x := ⟨satisfaction, formalVirtue, materialObject⟩

/-- ST Suppl. 12.2. Reconciliation as an end (objection 1). -/
theorem reconciliation_as_an_end_would_classify_satisfaction_as_charity_alone_only_if_end_and_eliciting_object_coincided
    (E : Type)
    (satisfaction : E)
    (aimsAtFriendship elicitedByCharityAlone : E → Prop)
    (reconciliation : aimsAtFriendship satisfaction)
    (transfer : ∀ x, aimsAtFriendship x → elicitedByCharityAlone x)
    : elicitedByCharityAlone satisfaction := transfer satisfaction reconciliation

/-- ST Suppl. 12.2. Justice and the causes of fault (objection 2). -/
theorem excluding_justice_from_operations_on_passions_would_require_an_unqualified_limit_to_its_effects
    (E : Type)
    (satisfaction : E)
    (restrainsPassions actOfJustice : E → Prop)
    (causesOfFault : restrainsPassions satisfaction)
    (restriction : ∀ x, actOfJustice x → ¬ restrainsPassions x)
    : ¬ actOfJustice satisfaction := fun h => restriction satisfaction h causesOfFault

/-- ST Suppl. 12.2. Caution concerning the future (objection 3). -/
theorem anticipatory_caution_would_exclude_justice_only_if_it_belonged_exclusively_to_prudence
    (E : Type)
    (satisfaction : E)
    (includesCaution actOfJustice : E → Prop)
    (prevention : includesCaution satisfaction)
    (exclusivity : ∀ x, includesCaution x → ¬ actOfJustice x)
    : ¬ actOfJustice satisfaction := exclusivity satisfaction prevention

/-- ST Suppl. 12.2. Rendering the honor due (contrary argument 1). -/
theorem honor_as_a_debt_falls_under_justice_under_the_criterion_invoked_with_anselm
    (E : Type)
    (satisfaction : E)
    (rendersWhatIsDue actOfJustice : E → Prop)
    (anselm : rendersWhatIsDue satisfaction)
    (debtCriterion : ∀ x, rendersWhatIsDue x → actOfJustice x)
    : actOfJustice satisfaction := debtCriterion satisfaction anselm

/-- ST Suppl. 12.2. An equality between things (contrary argument 2). -/
theorem reestablishing_equality_between_reparation_and_offense_supplies_the_mark_of_justice
    (E : Type)
    (act : E)
    (restoresProportion fallsUnderJustice : E → Prop)
    (amendment : restoresProportion act)
    (criterion : ∀ x, restoresProportion x → fallsUnderJustice x)
    : fallsUnderJustice act := criterion act amendment

/-- ST Suppl. 12.2. The immediate object and the further end (reply 1). -/
theorem reparation_can_be_elicited_by_justice_and_commanded_by_charity
    (E F : Type)
    (satisfaction : E)
    (justice charity : F)
    (elicitedBy commandedBy : E → F → Prop)
    (immediateEnd : elicitedBy satisfaction justice)
    (friendship : commandedBy satisfaction charity)
    : ∃ x y, elicitedBy satisfaction x ∧ commandedBy satisfaction y := ⟨justice, charity, immediateEnd, friendship⟩

/-- ST Suppl. 12.2. Addressing the causes of unjust acts (reply 2). -/
theorem justice_can_reach_a_passion_indirectly_as_the_cause_of_an_unjust_operation
    (E : Type)
    (passion operation : E)
    (causes : E → E → Prop)
    (matterOfJustice indirectlyAddressed : E → Prop)
    (source : causes passion operation)
    (publicAct : matterOfJustice operation)
    (prevention : ∀ x y, causes x y → matterOfJustice y → indirectlyAddressed x)
    : indirectlyAddressed passion := prevention passion operation source publicAct

/-- ST Suppl. 12.2. The share of prudence in every moral virtue (reply 3). -/
theorem prudential_determination_can_belong_to_an_act_of_justice
    (E : Type)
    (act : E)
    (justAct prudentiallyMeasured usesCaution : E → Prop)
    (justice : justAct act)
    (prudence : ∀ x, justAct x → prudentiallyMeasured x)
    (foresight : ∀ x, prudentiallyMeasured x → usesCaution x)
    : justAct act ∧ usesCaution act := ⟨justice, foresight act (prudence act justice)⟩

/-- ST Suppl. 12.3. Which causes can be cut away? (objection 1). -/
theorem requiring_elimination_of_every_cause_would_make_satisfaction_impossible_while_the_remote_inclination_persists
    (E : Type)
    (remote : E)
    (causeOfFault removedBySatisfaction : E → Prop)
    (root : causeOfFault remote)
    (persists : ¬ removedBySatisfaction remote)
    : ¬ (∀ x, causeOfFault x → removedBySatisfaction x) := fun h => persists (h remote root)

/-- ST Suppl. 12.3. The strength of a cause (objection 2). -/
theorem inability_to_remove_a_fault_unaided_does_not_imply_inability_to_remove_its_occasion_without_a_causal_strength_rule
    (E : Type)
    (person : E)
    (canRemoveFaultUnaided canRemoveOccasionUnaided : E → Prop)
    (limit : ¬ canRemoveFaultUnaided person)
    (proposedOrder : ∀ x, canRemoveOccasionUnaided x → canRemoveFaultUnaided x)
    : ¬ canRemoveOccasionUnaided person := fun h => limit (proposedOrder person h)

/-- ST Suppl. 12.3. Penance and the future (objection 3). -/
theorem exclusive_reference_to_the_past_would_rule_out_every_preservative_feature
    (E : Type)
    (satisfaction : E)
    (onlyRetrospective guardsAgainstSuggestions : E → Prop)
    (penitentialLookback : onlyRetrospective satisfaction)
    (exclusivity : ∀ x, onlyRetrospective x → ¬ guardsAgainstSuggestions x)
    : ¬ guardsAgainstSuggestions satisfaction := exclusivity satisfaction penitentialLookback

/-- ST Suppl. 12.3. An absent phrase about past offense (objection 4). -/
theorem omission_of_explicit_reference_to_the_past_would_be_fatal_only_if_every_definition_had_to_name_it
    (E : Type)
    (wordingOfDefinition : E)
    (namesPrecedingOffense adequate : E → Prop)
    (wording : ¬ namesPrecedingOffense wordingOfDefinition)
    (test : ∀ x, adequate x → namesPrecedingOffense x)
    : ¬ adequate wordingOfDefinition := fun h => wording (test wordingOfDefinition h)

/-- ST Suppl. 12.3. The different words of Anselm (objection 5). -/
theorem different_characteristics_in_two_definitions_would_be_inconsistent_only_under_a_completeness_requirement
    (E : Type)
    (augustine anselm : E)
    (namesPreventiveAction adequate : E → Prop)
    (firstWords : namesPreventiveAction augustine)
    (secondWords : ¬ namesPreventiveAction anselm)
    (uniformity : ∀ x y, adequate x → adequate y → (namesPreventiveAction x ↔ namesPreventiveAction y))
    : ¬ (adequate augustine ∧ adequate anselm) := fun h => secondWords ((uniformity augustine anselm h.1 h.2).mp firstWords)

/-- ST Suppl. 12.3. The honor rendered by an innocent person (objection 6). -/
theorem an_innocent_person_rendering_due_honor_refutes_an_unqualified_identification_with_penitential_satisfaction
    (E : Type)
    (innocent : E)
    (rendersHonor makesReparation : E → Prop)
    (worship : rendersHonor innocent)
    (noPastFault : ¬ makesReparation innocent)
    : ¬ (∀ x, rendersHonor x → makesReparation x) := fun h => noPastFault (h innocent worship)

/-- ST Suppl. 12.3. Proximate causes and the remote fomes (reply 1). -/
theorem removing_proximate_occasions_is_compatible_with_persistence_of_a_remote_inclination
    (E : Type)
    (occasion root : E)
    (removed : E → Prop)
    (amendment : removed occasion)
    (remotePersistence : ¬ removed root)
    : occasion ≠ root := fun h => remotePersistence (h ▸ amendment)

/-- ST Suppl. 12.3. Privation, occasion and divine aid (reply 2). -/
theorem an_occasion_without_a_necessary_consequence_is_not_a_sufficient_cause_of_moral_fault
    (E : Type)
    (caseOfTemptation : E)
    (occasion commitsFault : E → Prop)
    (opportunity : occasion caseOfTemptation)
    (resistance : ¬ commitsFault caseOfTemptation)
    : ¬ (∀ x, occasion x → commitsFault x) := fun h => resistance (h caseOfTemptation opportunity)

/-- ST Suppl. 12.3. A curative and a preservative medicine (reply 3). -/
theorem primary_compensation_and_consequential_prevention_can_belong_to_one_work
    (E : Type)
    (work : E)
    (compensatesPast preservesFuture : E → Prop)
    (reparation : compensatesPast work)
    (medicine : preservesFuture work)
    : ∃ x, compensatesPast x ∧ preservesFuture x := ⟨work, reparation, medicine⟩

/-- ST Suppl. 12.3. Looking back and looking forward (reply 4). -/
theorem preventing_a_recurrence_and_rejecting_a_prior_fault_can_concern_the_same_occasions_in_opposite_orders
    (E : Type)
    (formerFault occasion : E)
    (repudiatesBecause avoidsToPrevent : E → E → Prop)
    (past : repudiatesBecause occasion formerFault)
    (future : avoidsToPrevent occasion formerFault)
    : ∃ x y, repudiatesBecause x y ∧ avoidsToPrevent x y := ⟨occasion, formerFault, past, future⟩

/-- ST Suppl. 12.3. Several descriptions of the same thing (reply 5). -/
theorem different_aspects_can_be_true_of_one_thing_without_two_descriptions_being_identical
    (E F : Type)
    (satisfaction : E)
    (cure prevention : F)
    (hasAspect : E → F → Prop)
    (first : hasAspect satisfaction cure)
    (second : hasAspect satisfaction prevention)
    (distinction : cure ≠ prevention)
    : ∃ x y, x ≠ y ∧ hasAspect satisfaction x ∧ hasAspect satisfaction y := ⟨cure, prevention, distinction, first, second⟩

/-- ST Suppl. 12.3. Honor due by reason of guilt (reply 6). -/
theorem honor_owed_because_of_fault_presupposes_a_fault_in_a_way_general_worship_does_not
    (E : Type)
    (innocent : E)
    (guiltyOfEarlierFault owesReparativeHonor : E → Prop)
    (innocence : ¬ guiltyOfEarlierFault innocent)
    (debtByFault : ∀ x, owesReparativeHonor x → guiltyOfEarlierFault x)
    : ¬ owesReparativeHonor innocent := fun h => innocence (debtByFault innocent h)

end Aquinas.Supplement
