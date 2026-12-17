import Scholasticism.Aquinas.SupplementForgottenFaults

namespace Aquinas.Supplement

/-- ST Suppl. 11.1. An apparent conflict with charity (objection 1). -/
theorem an_argument_from_charity_to_disclosure_requires_the_absence_of_any_nonrevealing_remedy
    (E : Type)
    (caseOfDanger : E)
    (dutyOfCare noAlternative requiresDisclosure : E → Prop)
    (charitableDuty : dutyOfCare caseOfDanger)
    (obstacle : noAlternative caseOfDanger)
    (exceptionalRule : ∀ x, dutyOfCare x → noAlternative x → requiresDisclosure x)
    : requiresDisclosure caseOfDanger := exceptionalRule caseOfDanger charitableDuty obstacle

/-- ST Suppl. 11.1. A command from a superior (objection 2). -/
theorem a_later_ecclesial_command_could_release_the_duty_only_if_the_duty_were_merely_ecclesiastical
    (E : Type)
    (obligation : E)
    (purelyEcclesial contraryOrder couldBeLifted : E → Prop)
    (originClaim : purelyEcclesial obligation)
    (order : contraryOrder obligation)
    (relativePower : ∀ x, purelyEcclesial x → contraryOrder x → couldBeLifted x)
    : couldBeLifted obligation := relativePower obligation originClaim order

/-- ST Suppl. 11.1. The conscience of a witness or superior (objection 3). -/
theorem a_conflict_of_witness_and_confessor_would_require_the_two_capacities_to_share_the_same_evidence
    (E : Type)
    (fact : E)
    (knownAsConfessor knownAsWitness mustTestify : E → Prop)
    (confessionalKnowledge : knownAsConfessor fact)
    (transfer : ∀ f, knownAsConfessor f → knownAsWitness f)
    (witnessRule : ∀ f, knownAsWitness f → mustTestify f)
    : mustTestify fact := witnessRule fact (transfer fact confessionalKnowledge)

/-- ST Suppl. 11.1. A contested promotion (objection 4). -/
theorem an_objection_to_appointment_would_disclose_a_confession_only_if_the_ground_were_uniquely_identifiable
    (E : Type)
    (opposition : E)
    (objectsToPromotion impliesKnownFault revealsConfession : E → Prop)
    (intervention : objectsToPromotion opposition)
    (uniqueness : ∀ x, objectsToPromotion x → impliesKnownFault x)
    (impliedSource : ∀ x, impliesKnownFault x → revealsConfession x)
    : revealsConfession opposition := impliedSource opposition (uniqueness opposition intervention)

/-- ST Suppl. 11.1. Word, sign and any other mode (contrary argument 1). -/
theorem an_indirect_sign_disclosing_the_penitent_falls_under_the_decretals_nonbetrayal_rule
    (E : Type)
    (gesture : E)
    (identifiesPenitent permitted : E → Prop)
    (identification : identifiesPenitent gesture)
    (decretal : ∀ x, identifiesPenitent x → ¬ permitted x)
    : ¬ permitted gesture := decretal gesture identification

/-- ST Suppl. 11.1. The minister’s conformity to God (contrary argument 2). -/
theorem the_ministers_conformity_to_divine_covering_of_fault_supports_concealment
    (E : Type)
    (fault : E)
    (coveredByGod ministerShouldCover : E → Prop)
    (divineAct : coveredByGod fault)
    (representation : ∀ x, coveredByGod x → ministerShouldCover x)
    : ministerShouldCover fault := representation fault divineAct

/-- ST Suppl. 11.1. The sacrament and the absent purpose (reply 1). -/
theorem lack_of_a_purpose_of_amendment_can_block_fruit_without_removing_the_duty_of_secrecy
    (E : Type)
    (hearing : E)
    (sacramentalHearing purposeOfAmendment owesSecrecy : E → Prop)
    (actualHearing : sacramentalHearing hearing)
    (defect : ¬ purposeOfAmendment hearing)
    (obligation : ∀ x, sacramentalHearing x → owesSecrecy x)
    : owesSecrecy hearing ∧ ¬ purposeOfAmendment hearing := ⟨obligation hearing actualHearing, defect⟩

/-- ST Suppl. 11.1. The reach of the superior’s command (reply 2). -/
theorem an_order_limited_to_a_human_forum_cannot_compel_disclosure_of_knowledge_acquired_only_in_the_confessional_capacity
    (E : Type)
    (fact : E)
    (independentlyKnown withinScopeOfOrder : E → Prop)
    (confessionOnly : ¬ independentlyKnown fact)
    (jurisdiction : ∀ f, withinScopeOfOrder f → independentlyKnown f)
    : ¬ withinScopeOfOrder fact := fun h => confessionOnly (jurisdiction fact h)

/-- ST Suppl. 11.1. Testimony and government in their own forums (reply 3). -/
theorem the_internal_and_external_forums_impose_obligations_relative_to_how_the_fact_was_received
    (E : Type)
    (matter : E)
    (entrustedInConfession receivedExternally mustUseAsExternalEvidence : E → Prop)
    (internalKnowledge : entrustedInConfession matter)
    (noExternalSource : ¬ receivedExternally matter)
    (forumRule : ∀ f, mustUseAsExternalEvidence f → receivedExternally f)
    : entrustedInConfession matter ∧ ¬ mustUseAsExternalEvidence matter := ⟨internalKnowledge, fun h => noExternalSource (forumRule matter h)⟩

/-- ST Suppl. 11.1. Several grounds of unfitness (reply 4). -/
theorem opposition_to_an_appointment_does_not_uniquely_identify_a_criminal_ground
    (E : Type)
    (immature : E)
    (unfitForPromotion knownCrime : E → Prop)
    (ageRequirement : unfitForPromotion immature)
    (innocentGround : ¬ knownCrime immature)
    : ¬ (∀ x, unfitForPromotion x → knownCrime x) := fun h => innocentGround (h immature ageRequirement)

/-- ST Suppl. 11.2. Incidental matters disclosed at confession (objection 1). -/
theorem extending_the_direct_seal_to_every_detail_of_an_encounter_needs_a_common_status_for_all_its_contents
    (E : Type)
    (incidentalDetail : E)
    (mentionedInHearing directObjectOfSeal : E → Prop)
    (incidentalMention : mentionedInHearing incidentalDetail)
    (proposedScope : ∀ x, mentionedInHearing x → directObjectOfSeal x)
    : directObjectOfSeal incidentalDetail := proposedScope incidentalDetail incidentalMention

/-- ST Suppl. 11.2. A private confidence received under a promise (objection 2). -/
theorem a_promise_to_keep_a_secret_as_if_sealed_would_confer_the_seal_only_if_the_form_of_promising_were_sufficient
    (E : Type)
    (confidence : E)
    (promisedAsSealed sacramentallySealed : E → Prop)
    (promise : promisedAsSealed confidence)
    (proposedEquivalence : ∀ x, promisedAsSealed x → sacramentallySealed x)
    : sacramentallySealed confidence := proposedEquivalence confidence promise

/-- ST Suppl. 11.2. Annexation to the sacrament (contrary argument 1). -/
theorem what_is_directly_under_a_sacramental_seal_must_fall_within_its_sacramental_object
    (E : Type)
    (unrelatedMatter : E)
    (belongsToSacramentalObject directlySealed : E → Prop)
    (outsideScope : ¬ belongsToSacramentalObject unrelatedMatter)
    (annexation : ∀ x, directlySealed x → belongsToSacramentalObject x)
    : ¬ directlySealed unrelatedMatter := fun h => outsideScope (annexation unrelatedMatter h)

/-- ST Suppl. 11.2. A duty with a different ground (reply 2). -/
theorem a_duty_from_private_promise_can_exist_without_a_sacramental_seal
    (E : Type)
    (confidence : E)
    (acceptedUnderPromise owesSilence sacramentallySealed : E → Prop)
    (promise : acceptedUnderPromise confidence)
    (obligation : ∀ x, acceptedUnderPromise x → owesSilence x)
    (outsideRite : ¬ sacramentallySealed confidence)
    : owesSilence confidence ∧ ¬ sacramentallySealed confidence := ⟨obligation confidence promise, outsideRite⟩

/-- ST Suppl. 11.3. The interpreter’s obligation (objection 1). -/
theorem an_interpreter_can_be_bound_to_silence_without_being_ordained
    (E : Type)
    (interpreter : E)
    (hearsForTranslation priest owesSilence : E → Prop)
    (hearing : hearsForTranslation interpreter)
    (layStatus : ¬ priest interpreter)
    (duty : ∀ x, hearsForTranslation x → owesSilence x)
    : ∃ x, owesSilence x ∧ ¬ priest x := ⟨interpreter, duty interpreter hearing, layStatus⟩

/-- ST Suppl. 11.3. The lay hearer in necessity (objection 2). -/
theorem a_lay_hearer_in_necessity_can_receive_a_confidence_that_requires_silence
    (E : Type)
    (layHearer : E)
    (hearsInNecessity boundToKeep : E → Prop)
    (emergency : hearsInNecessity layHearer)
    (reception : ∀ x, hearsInNecessity x → boundToKeep x)
    : boundToKeep layHearer := reception layHearer emergency

/-- ST Suppl. 11.3. A fraudulent pretender (objection 3). -/
theorem an_impostors_lack_of_office_does_not_justify_betrayal_of_what_was_received
    (E : Type)
    (impostor : E)
    (holdsOffice acceptedUnderAppearance mayBetray : E → Prop)
    (fraud : ¬ holdsOffice impostor)
    (trust : acceptedUnderAppearance impostor)
    (duty : ∀ x, acceptedUnderAppearance x → ¬ mayBetray x)
    : ¬ holdsOffice impostor ∧ ¬ mayBetray impostor := ⟨fraud, duty impostor trust⟩

/-- ST Suppl. 11.3. The strict ministerial sense (contrary argument 1). -/
theorem the_seal_in_its_strict_ministerial_sense_implies_priestly_office
    (E : Type)
    (holdsStrictSeal ministerOfPenance priest : E → Prop)
    (attachment : ∀ x, holdsStrictSeal x → ministerOfPenance x)
    (ministry : ∀ x, ministerOfPenance x → priest x)
    : ∀ x, holdsStrictSeal x → priest x := fun x h => ministry x (attachment x h)

/-- ST Suppl. 11.3. The mode in which the priest knows (contrary argument 2). -/
theorem the_authority_to_know_as_sacramental_minister_is_restricted_to_the_appropriate_office
    (E : Type)
    (actsAsDivineMinisterForHearing priest : E → Prop)
    (listener : E)
    (asMinister : actsAsDivineMinisterForHearing listener)
    (office : ∀ x, actsAsDivineMinisterForHearing x → priest x)
    : priest listener := office listener asMinister

end Aquinas.Supplement
