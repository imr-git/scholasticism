import Scholasticism.Aquinas.SupplementCapacityAndEvidence

namespace Aquinas.Supplement

/-- ST Suppl. 58.2. A proposed uniformity of causal powers (objection 1). -/
theorem inability_to_stop_ordinary_bodily_actions_blocks_the_disputed_case_only_if_the_permission_to_interfere_is_uniform
    (E : Type)
    (walking maritalAct : E)
    (couldPrevent : E → Prop)
    (ordinaryCase : ¬ couldPrevent walking)
    (uniformity : couldPrevent maritalAct → couldPrevent walking)
    : ¬ couldPrevent maritalAct := fun h => ordinaryCase (uniformity h)

/-- ST Suppl. 58.2. A greater and a lesser power (objection 2). -/
theorem a_ranking_of_powers_excludes_interference_only_if_the_higher_power_never_permits_it
    (E : Type)
    (higher lower : E)
    (strength : E → Nat)
    (canImpede : E → E → Prop)
    (ranking : strength lower < strength higher)
    (objectorsRule : ∀ x y, strength x < strength y → ¬ canImpede x y)
    : ¬ canImpede lower higher := objectorsRule lower higher ranking

/-- ST Suppl. 58.2. The third objection about remedies (objection 3). -/
theorem if_every_alleged_case_has_an_available_remedy_it_cannot_supply_a_permanent_impediment
    (E : Type)
    (caseAtIssue : E)
    (remediable permanent diriment : E → Prop)
    (allegedRemedy : remediable caseAtIssue)
    (permanence : ∀ x, permanent x → ¬ remediable x)
    (bar : ∀ x, diriment x → permanent x)
    : ¬ diriment caseAtIssue := fun h => permanence caseAtIssue (bar caseAtIssue h) allegedRemedy

/-- ST Suppl. 58.2. Uniformity across partners (objection 4). -/
theorem a_uniform_underlying_capacity_requires_a_partner_independent_effect_only_if_no_other_input_matters
    (E : Type)
    (first second : E)
    (underlyingCapacity : E → Nat)
    (effect : E → Prop)
    (same : underlyingCapacity first = underlyingCapacity second)
    (soleInput : ∀ x y, underlyingCapacity x = underlyingCapacity y → (effect x ↔ effect y))
    : effect first ↔ effect second := soleInput first second same

/-- ST Suppl. 58.2. The cited decretal (contrary argument 1). -/
theorem the_decretal_cited_in_the_contrary_conditions_permission_to_separate_on_inability_to_remedy_the_case
    (E : Type)
    (situation : E)
    (allegedImpediment remediable maySeparate : E → Prop)
    (caseAtIssue : allegedImpediment situation ∧ ¬ remediable situation)
    (reportedCanon : ∀ x, allegedImpediment x → ¬ remediable x → maySeparate x)
    : maySeparate situation := reportedCanon situation caseAtIssue.1 caseAtIssue.2

/-- ST Suppl. 58.2. The argument from Job (contrary argument 2). -/
theorem the_argument_from_job_and_the_human_example_requires_a_transfer_from_superior_power_to_the_same_kind_of_effect
    (E : Type)
    (human allegedAgent : E)
    (strength : E → Nat)
    (couldCauseInability : E → Prop)
    (passageReading : strength human < strength allegedAgent)
    (humanExample : couldCauseInability human)
    (transfer : ∀ x y, strength x < strength y → couldCauseInability x → couldCauseInability y)
    : couldCauseInability allegedAgent := transfer human allegedAgent passageReading humanExample

theorem a_partner_specific_impediment_does_not_justify_the_unrestricted_remarriage_bar_of_the_intrinsic_case
    (Person : Type) (firstPartner otherPartner : Person) (canPerformWith : Person → Prop)
    (onePartner : ¬ canPerformWith firstPartner) (anotherPartner : canPerformWith otherPartner) :
    firstPartner ≠ otherPartner ∧ ¬ (∀ p, ¬ canPerformWith p) :=
  ⟨fun h => onePartner (h.symm ▸ anotherPartner), fun h => h otherPartner anotherPartner⟩

/-- ST Suppl. 58.2. The author’s proposed reason for special permission (reply 1). -/
theorem selective_permission_in_the_historical_explanation_does_not_entail_permission_to_interfere_with_every_bodily_act
    (E : Type)
    (generative ordinary : E)
    (especiallyPermitted : E → Prop)
    (account : especiallyPermitted generative ∧ ¬ especiallyPermitted ordinary)
    : ¬ (∀ x, especiallyPermitted x) := fun h => account.2 (h ordinary)

/-- ST Suppl. 58.2. Permission and forcible overcoming (reply 2). -/
theorem permission_for_an_interference_is_consistent_with_the_permitting_agents_superior_power
    (E : Type)
    (divine subordinate : E)
    (power : E → Nat)
    (permitsInterferenceBy : E → E → Prop)
    (rank : power subordinate < power divine)
    (permission : permitsInterferenceBy divine subordinate)
    : permitsInterferenceBy divine subordinate ∧ ¬ power divine < power subordinate := ⟨permission, Nat.lt_asymm rank⟩

/-- ST Suppl. 58.2. Permanence relative to permissible human means (reply 3). -/
theorem the_existence_of_a_hypothetical_remedy_does_not_make_a_case_remediable_by_permitted_human_means
    (E : Type)
    (r : E)
    (conceivable permittedHuman succeeds : E → Prop)
    (oneCandidate : conceivable r)
    (excluded : ∀ x, succeeds x → ¬ permittedHuman x)
    : (∃ x, conceivable x) ∧ ¬ (∃ x, succeeds x ∧ permittedHuman x) := ⟨⟨r, oneCandidate⟩, fun h => h.elim (fun x hx => excluded x hx.1 hx.2)⟩

/-- ST Suppl. 58.2. The category of an agent choosing its effects (reply 4). -/
theorem a_selective_cause_in_the_authors_model_can_differ_by_partner_without_a_difference_in_the_general_capacity
    (E : Type)
    (first second : E)
    (underlyingCapacity : E → Nat)
    (selectivelyAffected : E → Prop)
    (sameness : underlyingCapacity first = underlyingCapacity second)
    (differentResponse : selectivelyAffected first ∧ ¬ selectivelyAffected second)
    : ¬ (∀ x y, underlyingCapacity x = underlyingCapacity y → (selectivelyAffected x ↔ selectivelyAffected y)) := fun h => differentResponse.2 ((h first second sameness).mp differentResponse.1)

/-- ST Suppl. 58.3. Comparing reception of baptism with contracting marriage (objection 1). -/
theorem eligibility_for_baptism_transfers_to_marriage_only_if_consent_has_the_same_causal_place_in_both
    (E : Type)
    (individual : E)
    (mayReceiveBaptism mayContractMarriage : E → Prop)
    (baptismalCase : mayReceiveBaptism individual)
    (comparison : ∀ x, mayReceiveBaptism x → mayContractMarriage x)
    : mayContractMarriage individual := comparison individual baptismalCase

/-- ST Suppl. 58.3. Capacity for an act and for consent (objection 2). -/
theorem bodily_capacity_excludes_every_impediment_only_if_the_intellectual_capacity_for_consent_is_irrelevant
    (E : Type)
    (party : E)
    (canPerformBodilyAct noImpediment : E → Prop)
    (physicalCondition : canPerformBodilyAct party)
    (exhaustive : ∀ x, canPerformBodilyAct x → noImpediment x)
    : noImpediment party := exhaustive party physicalCondition

/-- ST Suppl. 58.3. An objection about proof of permanence (objection 3). -/
theorem the_inference_from_uncertain_permanence_requires_permanence_to_be_necessary_even_for_defects_of_consent_at_the_time_of_contract
    (E : Type)
    (caseAtIssue : E)
    (knownPermanent canJudgeInvalid : E → Prop)
    (epistemic : ¬ knownPermanent caseAtIssue)
    (assumedRequirement : ∀ x, canJudgeInvalid x → knownPermanent x)
    : ¬ canJudgeInvalid caseAtIssue := fun h => epistemic (assumedRequirement caseAtIssue h)

/-- ST Suppl. 58.3. The mnemonic list (objection 4). -/
theorem omission_of_a_name_from_a_mnemonic_excludes_a_ground_only_if_every_ground_is_named_individually
    (E : Type)
    (ground : E)
    (namedSeparately excludesMarriage : E → Prop)
    (unlisted : ¬ namedSeparately ground)
    (assumption : ∀ x, excludesMarriage x → namedSeparately x)
    : ¬ excludesMarriage ground := fun h => unlisted (assumption ground h)

/-- ST Suppl. 58.3. A comparison with relevant error (contrary argument 1). -/
theorem a_more_radical_loss_of_rational_consent_is_a_ground_if_that_loss_is_the_explanation_in_the_error_case
    (E : Type)
    (error absence : E)
    (impairment : E → Nat)
    (preventsConsent : E → Prop)
    (ranking : impairment error < impairment absence)
    (priorCase : preventsConsent error)
    (transfer : ∀ x y, impairment x < impairment y → preventsConsent x → preventsConsent y)
    : preventsConsent absence := transfer error absence ranking priorCase

/-- ST Suppl. 58.3. Marriage as a contract (contrary argument 2). -/
theorem a_person_unable_to_give_the_particular_contractual_consent_cannot_form_a_marriage_by_that_consent
    (E : Type)
    (person : E)
    (canGiveConsent formsMarriage : E → Prop)
    (atThatTime : ¬ canGiveConsent person)
    (necessity : ∀ x, formsMarriage x → canGiveConsent x)
    : ¬ formsMarriage person := fun h => atThatTime (necessity person h)

def consentPossibleAtContract (hasUseOfReason : Nat → Prop) (contractDate : Nat) : Prop :=
  hasUseOfReason contractDate

theorem the_pertinent_time_for_the_exercise_of_reason_is_the_formation_of_the_contract
    (useAt : Nat → Prop) (lucid interrupted : Nat) (nowLucid : useAt lucid)
    (lacksAtOtherTime : ¬ useAt interrupted) :
    consentPossibleAtContract useAt lucid ∧ ¬ consentPossibleAtContract useAt interrupted ∧ lucid ≠ interrupted :=
  ⟨nowLucid, lacksAtOtherTime, fun h => lacksAtOtherTime (h ▸ nowLucid)⟩

/-- ST Suppl. 58.3. The cause of the sacrament at issue (reply 1). -/
theorem the_same_absence_of_personal_consent_can_be_irrelevant_to_one_rites_immediate_cause_and_decisive_for_the_other
    (E : Type)
    (baptism marriage : E)
    (requiresConsentAsCause canOccurWithoutIt : E → Prop)
    (firstCase : ¬ requiresConsentAsCause baptism ∧ canOccurWithoutIt baptism)
    (marriageRule : requiresConsentAsCause marriage)
    (necessity : ∀ x, requiresConsentAsCause x → ¬ canOccurWithoutIt x)
    : canOccurWithoutIt baptism ∧ ¬ canOccurWithoutIt marriage := ⟨firstCase.2, necessity marriage marriageRule⟩

/-- ST Suppl. 58.3. Two possible impeded operations (reply 2). -/
theorem performance_can_remain_possible_when_the_consent_required_for_marriage_is_absent
    (E : Type)
    (party : E)
    (bodilyAble hasConsent validContract : E → Prop)
    (facts : bodilyAble party ∧ ¬ hasConsent party)
    (needsConsent : ∀ x, validContract x → hasConsent x)
    : bodilyAble party ∧ ¬ validContract party := ⟨facts.1, fun h => facts.2 (needsConsent party h)⟩

/-- ST Suppl. 58.3. A momentary defect at the constitutive act (reply 3). -/
theorem recovering_the_ability_to_consent_at_a_later_time_does_not_supply_consent_to_an_earlier_contract
    (E : Type)
    (first later : E)
    (useOfReason validContract : E → Prop)
    (timeline : ¬ useOfReason first ∧ useOfReason later)
    (requirement : ∀ t, validContract t → useOfReason t)
    : ¬ validContract first ∧ useOfReason later := ⟨fun h => timeline.1 (requirement first h), timeline.2⟩

/-- ST Suppl. 58.3. Classification under error in the earlier list (reply 4). -/
theorem a_specific_absence_of_rational_consent_can_be_included_under_a_general_intellectual_defect_without_being_named_separately
    (E : Type)
    (caseAtIssue : E)
    (lacksReason intellectualGround lacksValidConsent : E → Prop)
    (caseFact : lacksReason caseAtIssue)
    (classification : ∀ x, lacksReason x → intellectualGround x)
    (contractRule : ∀ x, intellectualGround x → lacksValidConsent x)
    : intellectualGround caseAtIssue ∧ lacksValidConsent caseAtIssue := ⟨classification caseAtIssue caseFact, contractRule caseAtIssue (classification caseAtIssue caseFact)⟩

end Aquinas.Supplement
