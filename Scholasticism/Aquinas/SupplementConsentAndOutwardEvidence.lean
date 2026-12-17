import Scholasticism.Aquinas.SupplementMutualAndExpressedConsent

namespace Aquinas.Supplement

/-- ST Suppl. 45.4. The rule against benefiting from fraud (objection 1). -/
theorem preventing_gain_from_fraud_supports_an_internal_bond_only_if_every_other_sanction_depends_on_such_a_bond
    (E : Type)
    (deceiver : E)
    (fraudulent evadesConsequences boundInConscience : E → Prop)
    (wordsWithoutAssent : fraudulent deceiver)
    (noGain : ∀ x, fraudulent x → ¬ evadesConsequences x)
    (soleRemedy : ∀ x, ¬ boundInConscience x → evadesConsequences x)
    : ¬ ¬ boundInConscience deceiver := fun h => noGain deceiver wordsWithoutAssent (soleRemedy deceiver h)

/-- ST Suppl. 45.4. What one party can know of the other (objection 2). -/
theorem unknown_inward_assent_would_imply_fault_in_the_innocent_person_only_if_reasonable_reliance_were_insufficient
    (E : Type)
    (honestParty : E)
    (knowsOtherAssent blameworthy : E → Prop)
    (hiddenWill : ¬ knowsOtherAssent honestParty)
    (strictRule : ∀ x, ¬ knowsOtherAssent x → blameworthy x)
    : blameworthy honestParty := strictRule honestParty hiddenWill

/-- ST Suppl. 45.4. A decision on proved present words (objection 3). -/
theorem an_external_order_to_observe_the_first_union_entails_its_inward_validity_only_if_judgments_invariably_recover_the_facts
    (E : Type)
    (first : E)
    (externallyOrdered inwardlyValid : E → Prop)
    (reportedPractice : externallyOrdered first)
    (infallibleFactFinding : ∀ x, externallyOrdered x → inwardlyValid x)
    : inwardlyValid first := infallibleFactFinding first reportedPractice

/-- ST Suppl. 45.4. The decretal of Innocent III (contrary argument 1). -/
theorem the_decretals_consent_requirement_excludes_a_bond_despite_other_external_acts
    (E : Type)
    (caseAtIssue : E)
    (hasConsent ceremonies completeBond : E → Prop)
    (externals : ceremonies caseAtIssue)
    (lacking : ¬ hasConsent caseAtIssue)
    (decretalRule : ∀ x, completeBond x → hasConsent x)
    : ceremonies caseAtIssue ∧ ¬ completeBond caseAtIssue := ⟨externals, fun h => lacking (decretalRule caseAtIssue h)⟩

/-- ST Suppl. 45.4. The intention required (contrary argument 2). -/
theorem absence_of_inward_consent_precludes_the_intention_required_for_a_sacrament_in_the_case_of_simulation
    (E : Type)
    (caseAtIssue : E)
    (inwardAssent intendsMarriage sacramentalBond : E → Prop)
    (simulation : ¬ inwardAssent caseAtIssue)
    (intention : ∀ x, intendsMarriage x → inwardAssent x)
    (sacrament : ∀ x, sacramentalBond x → intendsMarriage x)
    : ¬ sacramentalBond caseAtIssue := fun h => simulation (intention caseAtIssue (sacrament caseAtIssue h))

structure EvidenceOfConjugalConsent where
  expressed : Bool
  evidentFraud : Bool

def judgmentFromConsentEvidence (e : EvidenceOfConjugalConsent) : Bool :=
  e.expressed && !e.evidentFraud

def actualMutualBond (e : EvidenceOfConjugalConsent) (first second : Bool) : Bool :=
  e.expressed && first && second

theorem identical_outward_words_can_support_one_external_judgment_while_hidden_assent_changes_the_truth_of_the_bond :
    ∃ evidence, judgmentFromConsentEvidence evidence = true ∧
      actualMutualBond evidence true true = true ∧ actualMutualBond evidence true false = false := by
  exact ⟨⟨true, false⟩, rfl, rfl, rfl⟩

/-- ST Suppl. 45.4. Two facts and two forums (reply 1). -/
theorem lack_of_assent_can_preclude_the_actual_bond_while_fraud_remains_punishable_in_both_forums
    (E : Type)
    (person : E)
    (lacksAssent falseWords bound liableInPenance liableInCourt : E → Prop)
    (absence : lacksAssent person)
    (fraud : falseWords person)
    (reality : ∀ x, lacksAssent x → ¬ bound x)
    (sanctions : ∀ x, falseWords x → liableInPenance x ∧ liableInCourt x)
    : ¬ bound person ∧ liableInPenance person ∧ liableInCourt person := ⟨reality person absence, sanctions person fraud⟩

/-- ST Suppl. 45.4. Defect in the bond and good-faith reliance (reply 2). -/
theorem absence_of_one_persons_inward_assent_and_the_other_persons_reasonable_reliance_have_distinct_consequences
    (E : Type)
    (caseAtIssue : E)
    (bothAssent trueMarriage reasonableReliance manifestFraud innocentOfFault : E → Prop)
    (simulation : ¬ bothAssent caseAtIssue)
    (realBond : ∀ x, trueMarriage x → bothAssent x)
    (reliance : reasonableReliance caseAtIssue ∧ ¬ manifestFraud caseAtIssue)
    (excuse : ∀ x, reasonableReliance x → ¬ manifestFraud x → innocentOfFault x)
    : ¬ trueMarriage caseAtIssue ∧ innocentOfFault caseAtIssue := ⟨fun h => simulation (realBond caseAtIssue h), excuse caseAtIssue reliance.1 reliance.2⟩

/-- ST Suppl. 45.4. A just judgment mistaken about a fact (reply 3). -/
theorem a_correct_application_of_the_evidence_rule_can_be_mistaken_about_the_actual_first_union
    (E : Type)
    (first : E)
    (supportsPresumption externallyUpheld actualBond : E → Prop)
    (factsShown : supportsPresumption first)
    (judicialRule : ∀ x, supportsPresumption x → externallyUpheld x)
    (hiddenFact : ¬ actualBond first)
    : externallyUpheld first ∧ ¬ actualBond first := ⟨judicialRule first factsShown, hiddenFact⟩

/-- ST Suppl. 45.5. The extent of parental authority (objection 1). -/
theorem parental_permission_is_necessary_only_if_the_personal_power_needed_for_consent_is_held_by_the_parent
    (E : Type)
    (daughter : E)
    (independentlyDisposes fatherPermits trueMarriage : E → Prop)
    (allegedDependency : ¬ independentlyDisposes daughter)
    (refusal : ¬ fatherPermits daughter)
    (transferRule : ∀ x, trueMarriage x → independentlyDisposes x ∨ fatherPermits x)
    : ¬ trueMarriage daughter := fun h => (transferRule daughter h).elim allegedDependency refusal

/-- ST Suppl. 45.5. The immediate effect in penance and marriage (objection 2). -/
theorem the_analogy_with_penance_requires_priestly_intervention_in_marriage_only_if_the_relevant_immediate_effects_are_alike
    (E : Type)
    (penance marriage : E)
    (includesParticipantAct requiresPriest : E → Prop)
    (both : includesParticipantAct penance ∧ includesParticipantAct marriage)
    (absolution : requiresPriest penance)
    (sameRule : ∀ x y, includesParticipantAct x → includesParticipantAct y → requiresPriest x → requiresPriest y)
    : requiresPriest marriage := sameRule penance marriage both.1 both.2 absolution

/-- ST Suppl. 45.5. A prohibition and baptism in private (objection 3). -/
theorem the_baptismal_comparison_needs_the_permissibility_of_private_administration_to_track_validity_across_both_sacraments
    (E : Type)
    (marriage : E)
    (validInPrivate prohibitedInPrivate : E → Prop)
    (prohibition : prohibitedInPrivate marriage)
    (allegedRule : ∀ x, validInPrivate x → ¬ prohibitedInPrivate x)
    : ¬ validInPrivate marriage := fun h => allegedRule marriage h prohibition

/-- ST Suppl. 45.5. Two prohibitions with potentially different effects (objection 4). -/
theorem prohibition_of_two_cases_implies_equal_invalidity_only_if_the_prohibition_touches_the_same_constitutive_condition
    (E : Type)
    (kinship clandestinity : E)
    (prohibited invalid : E → Prop)
    (prohibitions : prohibited kinship ∧ prohibited clandestinity)
    (prior : invalid kinship)
    (transfer : ∀ x y, prohibited x → prohibited y → invalid x → invalid y)
    : invalid clandestinity := transfer kinship clandestinity prohibitions.1 prohibitions.2 prior

/-- ST Suppl. 45.5. The efficient cause in either setting (contrary argument 1). -/
theorem an_efficient_cause_present_in_public_and_private_has_its_effect_in_both_cases_under_the_same_sufficiency_conditions
    (E : Type)
    (publicAct privateAct : E)
    (adequateConsent constitutes : E → Prop)
    (instances : adequateConsent publicAct ∧ adequateConsent privateAct)
    (rule : ∀ x, adequateConsent x → constitutes x)
    : constitutes publicAct ∧ constitutes privateAct := ⟨rule publicAct instances.1, rule privateAct instances.2⟩

/-- ST Suppl. 45.5. Matter and form in the private case (contrary argument 2). -/
theorem eligibility_and_present_words_supply_the_historical_material_and_formal_conditions_even_in_private
    (E : Type)
    (privateAct : E)
    (eligible presentExpression sacramental : E → Prop)
    (matter : eligible privateAct)
    (form : presentExpression privateAct)
    (sacramentalRule : ∀ x, eligible x → presentExpression x → sacramental x)
    : sacramental privateAct := sacramentalRule privateAct matter form

/-- ST Suppl. 45.5. Authority to educate and power over one’s own person (reply 1). -/
theorem parental_authority_for_education_is_compatible_with_the_childs_retained_personal_power_to_consent
    (E : Type)
    (daughter : E)
    (subjectToEducation freePersonalPower canConsentWithoutFather : E → Prop)
    (parentalRole : subjectToEducation daughter)
    (personalLiberty : freePersonalPower daughter)
    (freedomRule : ∀ x, freePersonalPower x → canConsentWithoutFather x)
    : subjectToEducation daughter ∧ canConsentWithoutFather daughter := ⟨parentalRole, freedomRule daughter personalLiberty⟩

/-- ST Suppl. 45.5. The bond and absolution as immediate effects (reply 2). -/
theorem sufficiency_for_the_immediate_nuptial_bond_is_compatible_with_insufficiency_for_penitential_absolution
    (E F : Type)
    (marriage penance : E)
    (bond absolution : F)
    (participantsSufficient : E → F → Prop)
    (selfObligation : participantsSufficient marriage bond)
    (priestlyRelease : ¬ participantsSufficient penance absolution)
    : ¬ (∀ x y a c, participantsSufficient x a → participantsSufficient y c) := fun h => priestlyRelease (h marriage penance bond absolution selfObligation)

/-- ST Suppl. 45.5. Different reasons for the historical discipline (reply 3). -/
theorem an_emergency_exception_for_baptism_is_compatible_with_a_different_ordinary_rule_for_marriage
    (E : Type)
    (baptism marriage : E)
    (sacramentOfNecessity emergencyException clandestinityProhibited : E → Prop)
    (differentNeeds : sacramentOfNecessity baptism ∧ ¬ sacramentOfNecessity marriage)
    (exceptionRule : ∀ x, sacramentOfNecessity x → emergencyException x)
    (ordinaryDiscipline : clandestinityProhibited marriage)
    : emergencyException baptism ∧ ¬ sacramentOfNecessity marriage ∧ clandestinityProhibited marriage := ⟨exceptionRule baptism differentNeeds.1, differentNeeds.2, ordinaryDiscipline⟩

/-- ST Suppl. 45.5. Whether the prohibition bears on an essential requirement (reply 4). -/
theorem a_valid_historical_private_union_and_an_ineligible_union_can_both_be_prohibited_for_different_reasons
    (E : Type)
    (privateAct ineligibleAct : E)
    (prohibited eligible valid : E → Prop)
    (twoProhibitions : prohibited privateAct ∧ prohibited ineligibleAct)
    (privateValidity : valid privateAct)
    (materialDefect : ¬ eligible ineligibleAct)
    (requirement : ∀ x, valid x → eligible x)
    : (∃ x, prohibited x ∧ valid x) ∧ (∃ x, prohibited x ∧ ¬ valid x) := ⟨⟨privateAct, twoProhibitions.1, privateValidity⟩, ⟨ineligibleAct, twoProhibitions.2, fun h => materialDefect (requirement ineligibleAct h)⟩⟩

end Aquinas.Supplement
