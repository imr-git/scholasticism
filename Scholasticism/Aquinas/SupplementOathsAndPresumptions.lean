import Scholasticism.Aquinas.SupplementConsentAndOutwardEvidence

namespace Aquinas.Supplement

/-- ST Suppl. 46.1. A prior oath and an intervening marriage (objection 1). -/
theorem the_prior_sworn_undertaking_defeats_a_later_union_only_if_its_original_object_remains_lawfully_performable
    (E : Type)
    (formerOath laterUnion : E)
    (permanentlyBinding : E → Prop)
    (excludes : E → E → Prop)
    (allegedPersistence : permanentlyBinding formerOath)
    (priority : ∀ x, permanentlyBinding x → excludes x laterUnion)
    : excludes formerOath laterUnion := priority formerOath allegedPersistence

/-- ST Suppl. 46.1. Divine and human attestation (objection 2). -/
theorem greater_strength_of_attestation_changes_an_effect_only_if_strength_alone_determines_what_the_utterance_performs
    (E : Type)
    (presentWord swornFuture : E)
    (strength : E → Nat)
    (effectsMarriage : E → Prop)
    (comparison : strength presentWord < strength swornFuture)
    (presentEffect : effectsMarriage presentWord)
    (transfer : ∀ x y, strength x < strength y → effectsMarriage x → effectsMarriage y)
    : effectsMarriage swornFuture := transfer presentWord swornFuture comparison presentEffect

/-- ST Suppl. 46.1. Hebrews on an oath ending controversy (objection 3). -/
theorem judicial_preference_for_an_oath_can_decide_between_two_claims_only_if_the_evidence_concerns_the_same_issue
    (E F : Type)
    (oath presentWord : E)
    (firstUnion : F)
    (evidenceAbout settlesOver : E → F → Prop)
    (stronger : E → E → Prop)
    (authority : stronger oath presentWord)
    (disputedScope : evidenceAbout oath firstUnion)
    (judicialRule : ∀ x y t, stronger x y → evidenceAbout x t → settlesOver x t)
    : settlesOver oath firstUnion := judicialRule oath presentWord firstUnion authority disputedScope

/-- ST Suppl. 46.1. What an oath adds (objection 4). -/
theorem an_added_effect_entails_marriage_only_if_increased_force_of_the_same_promise_is_excluded_as_an_alternative
    (E : Type)
    (swornPromise : E)
    (hasFurtherEffect marriage strongerPromise : E → Prop)
    (added : hasFurtherEffect swornPromise)
    (alternatives : ∀ x, hasFurtherEffect x → marriage x ∨ strongerPromise x)
    (exclusion : ¬ strongerPromise swornPromise)
    : marriage swornPromise := (alternatives swornPromise added).elim id (fun h => False.elim (exclusion h))

/-- ST Suppl. 46.1. The future remains future (contrary argument 1). -/
theorem retaining_the_temporal_meaning_of_a_future_promise_excludes_present_performance_after_confirmation
    (E F : Type)
    (simple sworn : E)
    (meaning : E → F)
    (futureMeaning : F)
    (marriageNow : E → Prop)
    (before : meaning simple = futureMeaning)
    (preservation : meaning sworn = meaning simple)
    (temporalRule : ∀ x, meaning x = futureMeaning → ¬ marriageNow x)
    : ¬ marriageNow sworn := temporalRule sworn (preservation.trans before)

/-- ST Suppl. 46.1. Why another act of consent remains (contrary argument 2). -/
theorem the_need_for_further_constitutive_consent_excludes_the_claim_that_the_prior_oath_already_completed_the_bond
    (E : Type)
    (oath : E)
    (stillNeedsConsent bondComplete : E → Prop)
    (promisedFuture : stillNeedsConsent oath)
    (completed : ∀ x, bondComplete x → ¬ stillNeedsConsent x)
    : ¬ bondComplete oath := fun h => completed oath h promisedFuture

/-- ST Suppl. 46.1. The lawfulness of keeping an oath (reply 1). -/
theorem a_later_change_in_lawful_disposal_can_end_the_duty_of_performing_the_earlier_oaths_object
    (E : Type)
    (earlier laterTime : E)
    (freelyDisposable lawfulPerformance dutyToPerform : E → Prop)
    (conditions : freelyDisposable earlier ∧ ¬ freelyDisposable laterTime)
    (lawfulObject : ∀ t, lawfulPerformance t ↔ freelyDisposable t)
    (divineLaw : ∀ t, dutyToPerform t → lawfulPerformance t)
    : lawfulPerformance earlier ∧ ¬ dutyToPerform laterTime := ⟨(lawfulObject earlier).mpr conditions.1, fun h => conditions.2 ((lawfulObject laterTime).mp (divineLaw laterTime h))⟩

/-- ST Suppl. 46.1. The object to which divine truth is applied (reply 2). -/
theorem strengthening_warrant_for_the_promised_object_does_not_strengthen_warrant_for_a_different_assertion
    (E : Type)
    (pledgedFuture existingUnion : E)
    (oathSupports : E → Prop)
    (object : oathSupports pledgedFuture)
    (scope : ∀ x, oathSupports x → x = pledgedFuture)
    (differentAssertions : existingUnion ≠ pledgedFuture)
    : oathSupports pledgedFuture ∧ ¬ oathSupports existingUnion := ⟨object, fun h => differentAssertions (scope existingUnion h)⟩

/-- ST Suppl. 46.1. Strengthening an obligation already made (reply 4). -/
theorem one_and_the_same_promised_object_can_carry_greater_liability_for_a_sworn_breach
    (E F : Type)
    (bare sworn : E)
    (promisedObject : E → F)
    (gravityOfBreach : E → Nat)
    (unchanged : promisedObject bare = promisedObject sworn)
    (strengthened : gravityOfBreach bare < gravityOfBreach sworn)
    : promisedObject bare = promisedObject sworn ∧ gravityOfBreach bare ≠ gravityOfBreach sworn := ⟨unchanged, Nat.ne_of_lt strengthened⟩

/-- ST Suppl. 46.2. The object of consent expressed by conduct (objection 1). -/
theorem consent_by_conduct_makes_a_marriage_only_if_the_conduct_expresses_the_marital_bond_itself
    (E F : Type)
    (act : E)
    (marriage : F)
    (expressesAssentTo : E → F → Prop)
    (establishesBond : E → Prop)
    (interpretation : expressesAssentTo act marriage)
    (efficacy : ∀ x, expressesAssentTo x marriage → establishesBond x)
    : establishesBond act := efficacy act interpretation

/-- ST Suppl. 46.2. Interpretative consent (objection 2). -/
theorem the_evidential_strength_of_a_sign_establishes_actual_consent_only_if_interpretation_constitutes_the_underlying_fact
    (E : Type)
    (caseAtIssue : E)
    (interpretedConsent actualConsent marriage : E → Prop)
    (sign : interpretedConsent caseAtIssue)
    (identification : ∀ x, interpretedConsent x → actualConsent x)
    (effect : ∀ x, actualConsent x → marriage x)
    : marriage caseAtIssue := effect caseAtIssue (identification caseAtIssue sign)

/-- ST Suppl. 46.2. The innocent party’s moral position (objection 3). -/
theorem absence_of_fault_in_a_good_faith_party_implies_a_real_marriage_only_if_ignorance_cannot_excuse
    (E : Type)
    (innocentParty : E)
    (genuinelyMarried atFault : E → Prop)
    (excused : ¬ atFault innocentParty)
    (unrestricted : ∀ x, ¬ genuinelyMarried x → atFault x)
    : ¬ ¬ genuinelyMarried innocentParty := fun h => excused (unrestricted innocentParty h)

/-- ST Suppl. 46.2. What restitution would require (objection 4). -/
theorem restoration_after_deceit_implies_an_existing_first_marriage_only_if_the_specific_remedy_presupposes_that_marriage
    (E : Type)
    (wrong : E)
    (requiresReparation requiresReturn priorMarriage : E → Prop)
    (deceivedParty : requiresReparation wrong)
    (monopoly : ∀ x, requiresReparation x → requiresReturn x)
    (presupposition : ∀ x, requiresReturn x → priorMarriage x)
    : priorMarriage wrong := presupposition wrong (monopoly wrong deceivedParty)

/-- ST Suppl. 46.2. Nicholas on the indispensability of consent (contrary argument 1). -/
theorem the_rule_ascribed_to_nicholas_makes_intercourse_insufficient_in_the_absence_of_consent
    (E : Type)
    (caseAtIssue : E)
    (intercourse consent marriage : E → Prop)
    (conduct : intercourse caseAtIssue)
    (absence : ¬ consent caseAtIssue)
    (nicholas : ∀ x, marriage x → consent x)
    : ∃ x, intercourse x ∧ ¬ marriage x := ⟨caseAtIssue, conduct, fun h => absence (nicholas caseAtIssue h)⟩

/-- ST Suppl. 46.2. Operation follows the bond (contrary argument 2). -/
theorem an_operation_is_not_the_efficient_cause_of_the_bond_which_is_prior_to_it_as_its_principle
    (E : Type)
    (marriage exercise : E)
    (prior : E → E → Prop)
    (efficientlyCauses : E → E → Prop)
    (orderOfOperation : prior marriage exercise)
    (asymmetry : ∀ x y, prior x y → ¬ prior y x)
    (priorityOfCause : ∀ x y, efficientlyCauses x y → prior x y)
    : ¬ efficientlyCauses exercise marriage := fun h => asymmetry marriage exercise orderOfOperation (priorityOfCause exercise marriage h)

theorem manifest_evidence_of_fraud_defeats_the_presumption_without_manufacturing_or_erasing_an_inward_assent
    (first second : Bool) :
    judgmentFromConsentEvidence ⟨true, false⟩ = true ∧
    judgmentFromConsentEvidence ⟨true, true⟩ = false ∧
    actualMutualBond ⟨true, false⟩ first second = actualMutualBond ⟨true, true⟩ first second ∧
    actualMutualBond ⟨true, false⟩ true false = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- ST Suppl. 46.2. Different objects of consent (reply 1). -/
theorem consent_to_the_particular_act_and_a_legal_presumption_of_consent_to_marriage_can_hold_without_actual_marital_consent
    (E : Type)
    (caseAtIssue : E)
    (consentsToAct presumedMaritalConsent inwardMaritalConsent : E → Prop)
    (actualObject : consentsToAct caseAtIssue)
    (presumption : presumedMaritalConsent caseAtIssue)
    (simulation : ¬ inwardMaritalConsent caseAtIssue)
    : ¬ (∀ x, consentsToAct x → presumedMaritalConsent x → inwardMaritalConsent x) := fun h => simulation (h caseAtIssue actualObject presumption)

/-- ST Suppl. 46.2. Different fault in the two parties (reply 3). -/
theorem good_faith_under_apparently_credible_circumstances_can_excuse_one_party_while_deceit_adds_fault_to_the_other
    (E : Type)
    (deceived deceiver : E)
    (goodFaith evidentFraud intentionalFraud excused liableForDeceit : E → Prop)
    (reliance : goodFaith deceived ∧ ¬ evidentFraud deceived)
    (deception : intentionalFraud deceiver)
    (ignorance : ∀ x, goodFaith x → ¬ evidentFraud x → excused x)
    (liability : ∀ x, intentionalFraud x → liableForDeceit x)
    : excused deceived ∧ liableForDeceit deceiver := ⟨ignorance deceived reliance.1 reliance.2, liability deceiver deception⟩

/-- ST Suppl. 46.2. Reparation before and after a subsequent marriage (reply 4). -/
theorem a_subsequent_binding_union_can_block_one_form_of_restitution_without_extinguishing_every_avenue_of_reparation
    (E : Type)
    (earlier laterTime : E)
    (priorRemedyAvailable alternativeReparationDue : E → Prop)
    (earlierCase : priorRemedyAvailable earlier)
    (laterCase : ¬ priorRemedyAvailable laterTime ∧ alternativeReparationDue laterTime)
    : (∃ t, priorRemedyAvailable t) ∧ (∃ t, ¬ priorRemedyAvailable t ∧ alternativeReparationDue t) := ⟨⟨earlier, earlierCase⟩, ⟨laterTime, laterCase⟩⟩

end Aquinas.Supplement
