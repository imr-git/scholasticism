import Scholasticism.Aquinas.SupplementKinship

namespace Aquinas.Supplement

/-- ST Suppl. 58.1. Correcting a judgment of permanent incapacity. -/
theorem a_counterinstance_defeats_the_judgment_of_permanent_incapacity
    (E F : Type)
    (person : E)
    (occasion : F)
    (performs : E → F → Prop)
    (evidence : performs person occasion)
    : ¬ (∀ t, ¬ performs person t) := fun permanent => permanent occasion evidence

/-- ST Suppl. 58.2. The scope of a reported incapacity. -/
theorem an_incapacity_relative_to_one_partner_does_not_establish_universal_incapacity
    (E : Type)
    (first second : E)
    (ableWith : E → Prop)
    (particularFailure : ¬ ableWith first)
    (elsewhere : ableWith second)
    : ¬ ableWith first ∧ ¬ (∀ x, ¬ ableWith x) := ⟨particularFailure, fun allPartners => allPartners second elsewhere⟩

/-- ST Suppl. 58.3. The time of an impairment. -/
theorem capacity_at_the_time_of_assent_matters_for_the_act_of_consent
    (E : Type)
    (lucid impaired : E)
    (hasReason presentlyAssents validConsent : E → Prop)
    (first : hasReason lucid)
    (assent : presentlyAssents lucid)
    (second : ¬ hasReason impaired)
    (formation : ∀ x, hasReason x → presentlyAssents x → validConsent x)
    (necessary : ∀ x, validConsent x → hasReason x)
    : validConsent lucid ∧ ¬ validConsent impaired := ⟨formation lucid first assent, fun h => second (necessary impaired h)⟩

/-- ST Suppl. 58.4. A penalty distinguished from an invalidating impediment. -/
theorem a_penal_prohibition_can_leave_a_subsequent_bond_valid
    (E : Type)
    (pair : E)
    (imposedProhibition constitutiveConsent valid prohibited : E → Prop)
    (penalty : imposedProhibition pair)
    (consent : constitutiveConsent pair)
    (rule : ∀ x, imposedProhibition x → prohibited x)
    (validity : ∀ x, constitutiveConsent x → valid x)
    : prohibited pair ∧ valid pair := ⟨rule pair penalty, validity pair consent⟩

/-- ST Suppl. 58.5. A historical presumption of age. -/
theorem a_legal_age_presumption_and_an_individual_capacity_test_can_diverge
    (E : Type)
    (person : E)
    (belowThreshold lacksCapacity : E → Prop)
    (age : belowThreshold person)
    (sourceException : ¬ lacksCapacity person)
    : ¬ (∀ x, belowThreshold x → lacksCapacity x) := fun h => sourceException (h person age)

/-- ST Suppl. 59.1. A shared educational intention. -/
theorem contrary_educational_intentions_defeat_a_postulate_of_common_intent
    (E : Type)
    (family : E)
    (contraryEnds commonAim suitableByThisTest : E → Prop)
    (conflict : contraryEnds family)
    (opposition : ∀ x, contraryEnds x → ¬ commonAim x)
    (education : ∀ x, suitableByThisTest x → commonAim x)
    : ¬ suitableByThisTest family := fun h => opposition family conflict (education family h)

/-- ST Suppl. 59.2. Natural and final perfection. -/
theorem natural_marriage_can_be_recognized_without_the_final_sacramental_perfection
    (E : Type)
    (union : E)
    (naturalOffice marriage finalPerfection : E → Prop)
    (office : naturalOffice union)
    (fulfilled : ∀ x, naturalOffice x → marriage x)
    (lacking : ¬ finalPerfection union)
    : marriage union ∧ ¬ finalPerfection union := ⟨fulfilled union office, lacking⟩

/-- ST Suppl. 59.3. Pauline counsel after one spouse converts. -/
theorem remaining_with_a_spouse_can_be_good_without_being_obligatory
    (E : Type)
    (union : E)
    (hopeOfConversion mayRemain mustRemain : E → Prop)
    (hope : hopeOfConversion union)
    (counsel : ∀ x, hopeOfConversion x → mayRemain x)
    (liberty : ¬ mustRemain union)
    : mayRemain union ∧ ¬ mustRemain union := ⟨counsel union hope, liberty⟩

/-- ST Suppl. 59.4. Baptism and a prior obligation. -/
theorem release_from_a_former_obligation_leaves_room_for_free_continuance
    (E : Type)
    (convert : E)
    (priorLifeEnded formerDuty stillObliged mayContinue : E → Prop)
    (baptism : priorLifeEnded convert)
    (original : formerDuty convert)
    (change : ∀ x, priorLifeEnded x → formerDuty x → ¬ stillObliged x)
    (freeChoice : mayContinue convert)
    : ¬ stillObliged convert ∧ mayContinue convert := ⟨change convert baptism original, freeChoice⟩

/-- ST Suppl. 59.5. Two cases in the interpretation of the Pauline privilege. -/
theorem the_disposition_of_the_departing_partner_changes_the_remarriage_case
    (E : Type)
    (peaceful hostile : E)
    (peacefulOffer urgesApostasy mayRemarry : E → Prop)
    (offer : peacefulOffer peaceful)
    (threat : urgesApostasy hostile)
    (firstRule : ∀ x, peacefulOffer x → ¬ mayRemarry x)
    (secondRule : ∀ x, urgesApostasy x → mayRemarry x)
    : ¬ mayRemarry peaceful ∧ mayRemarry hostile := ⟨firstRule peaceful offer, secondRule hostile threat⟩

/-- ST Suppl. 59.6. Offenses contrary to the goods of marriage. -/
theorem an_offense_generally_does_not_suffice_for_the_specified_separation
    (E : Type)
    (offense : E)
    (againstFidelity againstFaith qualifiesForSeparation : E → Prop)
    (first : ¬ againstFidelity offense)
    (second : ¬ againstFaith offense)
    (test : ∀ x, qualifiesForSeparation x → againstFidelity x ∨ againstFaith x)
    : ¬ qualifiesForSeparation offense := fun h => (test offense h).elim first second

/-- ST Suppl. 60.1. A husband’s lack of private authority. -/
theorem secular_immunity_does_not_entail_private_authority_to_kill
    (E : Type)
    (act : E)
    (civilImmunity privateKilling licit : E → Prop)
    (secularCase : civilImmunity act)
    (privateAct : privateKilling act)
    (limit : ∀ x, privateKilling x → ¬ licit x)
    : civilImmunity act ∧ ¬ licit act := ⟨secularCase, limit act privateAct⟩

/-- ST Suppl. 60.2. A partner-specific impediment after killing a spouse. -/
theorem an_impediment_relative_to_a_particular_partner_need_not_be_universal
    (E : Type)
    (intended other : E)
    (ineligibleWith : E → Prop)
    (particular : ineligibleWith intended)
    (differentCase : ¬ ineligibleWith other)
    : ineligibleWith intended ∧ ¬ (∀ x, ineligibleWith x) := ⟨particular, fun h => differentCase (h other)⟩

/-- ST Suppl. 61.1. The object available for an offering. -/
theorem one_cannot_offer_by_vow_what_is_already_due_to_another
    (E : Type)
    (renunciation : E)
    (infringesPriorClaim freeToOffer validUnilateralVow : E → Prop)
    (spousesClaim : infringesPriorClaim renunciation)
    (limit : ∀ x, infringesPriorClaim x → ¬ freeToOffer x)
    (vowRule : ∀ x, validUnilateralVow x → freeToOffer x)
    : ¬ validUnilateralVow renunciation := fun h => limit renunciation spousesClaim (vowRule renunciation h)

/-- ST Suppl. 61.2. Religious profession before consummation. -/
theorem the_spiritual_death_analogy_has_a_condition_of_nonconsummation
    (E : Type)
    (union : E)
    (spiritualBondOnly entersReligion released : E → Prop)
    (beforeUnion : spiritualBondOnly union)
    (profession : entersReligion union)
    (analogy : ∀ x, spiritualBondOnly x → entersReligion x → released x)
    : released union := analogy union beforeUnion profession

/-- ST Suppl. 61.3. The remaining spouse. -/
theorem the_permission_after_profession_uses_the_prior_release
    (E : Type)
    (remainingSpouse : E)
    (otherProfessedBeforeConsummation freeOfPriorBond mayWed : E → Prop)
    (profession : otherProfessedBeforeConsummation remainingSpouse)
    (preceding : ∀ x, otherProfessedBeforeConsummation x → freeOfPriorBond x)
    (widowhoodAnalogy : ∀ x, freeOfPriorBond x → mayWed x)
    : mayWed remainingSpouse := widowhoodAnalogy remainingSpouse (preceding remainingSpouse profession)

/-- ST Suppl. 62.1. Fault and the right to separate. -/
theorem the_innocence_of_an_injured_spouse_cannot_be_assumed_in_every_case
    (E : Type)
    (spouse : E)
    (equallyCulpable innocentParty mayInvokePrivilege : E → Prop)
    (equal : equallyCulpable spouse)
    (exclusion : ∀ x, equallyCulpable x → ¬ innocentParty x)
    (privilege : ∀ x, mayInvokePrivilege x → innocentParty x)
    : ¬ mayInvokePrivilege spouse := fun h => exclusion spouse equal (privilege spouse h)

/-- ST Suppl. 62.2. Correction and amendment. -/
theorem prior_amendment_ends_the_need_for_a_corrective_penalty
    (E : Type)
    (spouse : E)
    (amended requiresCorrection mustSeparateToCorrect : E → Prop)
    (repentance : amended spouse)
    (purpose : ∀ x, amended x → ¬ requiresCorrection x)
    (necessity : ∀ x, mustSeparateToCorrect x → requiresCorrection x)
    : ¬ mustSeparateToCorrect spouse := fun h => purpose spouse repentance (necessity spouse h)

/-- ST Suppl. 62.3. Private withdrawal and a public judgment. -/
theorem public_separation_requires_the_judgment_of_the_competent_court
    (E : Type)
    (separation : E)
    (judiciallyAuthorized permanentPublicSeparation privateWithdrawal : E → Prop)
    (absence : ¬ judiciallyAuthorized separation)
    (standard : ∀ x, permanentPublicSeparation x → judiciallyAuthorized x)
    (interim : privateWithdrawal separation)
    : privateWithdrawal separation ∧ ¬ permanentPublicSeparation separation := ⟨interim, fun h => absence (standard separation h)⟩

/-- ST Suppl. 62.4. Reciprocity in the judicial conclusion. -/
theorem the_same_sufficient_ground_can_apply_to_both_spouses
    (E : Type)
    (husband wife : E)
    (brokeFaith sufficientGround : E → Prop)
    (first : brokeFaith husband)
    (second : brokeFaith wife)
    (commonCriterion : ∀ x, brokeFaith x → sufficientGround x)
    : sufficientGround husband ∧ sufficientGround wife := ⟨commonCriterion husband first, commonCriterion wife second⟩

/-- ST Suppl. 62.5. A bond surviving separation. -/
theorem continuing_marriage_excludes_a_new_union_despite_separation
    (E : Type)
    (pair : E)
    (separated livingBond freeForNewUnion : E → Prop)
    (departure : separated pair)
    (persistence : livingBond pair)
    (exclusivity : ∀ x, livingBond x → ¬ freeForNewUnion x)
    : separated pair ∧ ¬ freeForNewUnion pair := ⟨departure, exclusivity pair persistence⟩

/-- ST Suppl. 62.6. Reconciliation and amendment. -/
theorem amendment_changes_the_corrective_reason_for_refusing_reconciliation
    (E : Type)
    (first second : E)
    (amended persistsInFault mayReconcile : E → Prop)
    (repentance : amended first)
    (persistence : persistsInFault second)
    (restored : ∀ x, amended x → mayReconcile x)
    (correction : ∀ x, persistsInFault x → ¬ mayReconcile x)
    : mayReconcile first ∧ ¬ mayReconcile second := ⟨restored first repentance, correction second persistence⟩

/-- ST Suppl. 63.1. The terminal condition of a marriage bond. -/
theorem death_terminates_the_specific_obstacle_from_a_previous_marriage
    (E : Type)
    (survivor : E)
    (spouseDied formerBondStillBinds barredByFormerBond : E → Prop)
    (death : spouseDied survivor)
    (duration : ∀ x, spouseDied x → ¬ formerBondStillBinds x)
    (barrier : ∀ x, barredByFormerBond x → formerBondStillBinds x)
    : ¬ barredByFormerBond survivor := fun h => duration survivor death (barrier survivor h)

/-- ST Suppl. 63.2. Sacramental form in a subsequent marriage. -/
theorem the_same_matter_and_form_criterion_applies_to_a_subsequent_marriage
    (E : Type)
    (subsequent : E)
    (eligiblePersons presentAssent sacrament : E → Prop)
    (matter : eligiblePersons subsequent)
    (form : presentAssent subsequent)
    (criterion : ∀ x, eligiblePersons x → presentAssent x → sacrament x)
    : sacrament subsequent := criterion subsequent matter form

end Aquinas.Supplement
