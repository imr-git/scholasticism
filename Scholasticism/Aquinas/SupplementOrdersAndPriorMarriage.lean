import Scholasticism.Aquinas.SupplementPriorVowsAndConsent

namespace Aquinas.Supplement

/-- ST Suppl. 53.3. Two sacraments and their acts (objection 1). -/
theorem shared_sacramental_status_removes_an_impediment_only_under_the_assumption_that_all_opposition_is_between_the_sacraments_as_such
    (E : Type)
    (orders marriage : E)
    (sacrament : E → Prop)
    (essentiallyOpposed impedes : E → E → Prop)
    (both : sacrament orders ∧ sacrament marriage)
    (sharedClass : ∀ x y, sacrament x → sacrament y → ¬ essentiallyOpposed x y)
    (soleGround : ∀ x y, impedes x y → essentiallyOpposed x y)
    : ¬ impedes orders marriage := fun h => sharedClass orders marriage both.1 both.2 (soleGround orders marriage h)

/-- ST Suppl. 53.3. An inaccurate report of the eastern rule (objection 2). -/
theorem an_eastern_example_can_be_transferred_only_if_both_the_practice_report_and_the_uniformity_of_discipline_are_granted
    (E : Type)
    (east west : E)
    (barsNewMarriage : E → Prop)
    (allegedPractice : ¬ barsNewMarriage east)
    (uniformity : barsNewMarriage west → barsNewMarriage east)
    : ¬ barsNewMarriage west := fun h => allegedPractice (uniformity h)

/-- ST Suppl. 53.3. Representing Christ and the Church (objection 3). -/
theorem the_signification_of_marriage_creates_a_positive_obligation_for_ministers_only_with_a_further_premise_about_signs
    (E : Type)
    (minister : E)
    (representsChrist shouldUseMaritalSign : E → Prop)
    (ministry : representsChrist minister)
    (unrestrictedSignRule : ∀ x, representsChrist x → shouldUseMaritalSign x)
    : shouldUseMaritalSign minister := unrestrictedSignRule minister ministry

/-- ST Suppl. 53.3. The place of minor orders (objection 4). -/
theorem shared_spiritual_purpose_would_bar_all_orders_from_marriage_only_if_purpose_were_the_entire_ground
    (E : Type)
    (minor sacred : E)
    (spiritual barsMarriage : E → Prop)
    (both : spiritual minor ∧ spiritual sacred)
    (eligibility : ¬ barsMarriage minor)
    (sameGround : ∀ x y, spiritual x → spiritual y → barsMarriage x → barsMarriage y)
    : ¬ barsMarriage sacred := fun h => eligibility (sameGround sacred minor both.2 both.1 h)

/-- ST Suppl. 53.3. Benefices, privilege and Alexander’s decretal (objection 5). -/
theorem common_eligibility_for_clerical_privileges_cannot_be_an_exhaustive_ground_of_a_bar_absent_in_minor_orders
    (E : Type)
    (minor sacred : E)
    (eligibleForBenefits barsMarriage : E → Prop)
    (shared : eligibleForBenefits minor ∧ eligibleForBenefits sacred)
    (alexander : ¬ barsMarriage minor)
    (proposedGround : ∀ x y, eligibleForBenefits x → eligibleForBenefits y → barsMarriage x → barsMarriage y)
    : ¬ barsMarriage sacred := fun h => alexander (proposedGround sacred minor shared.2 shared.1 h)

/-- ST Suppl. 53.3. The historical decretal on marriages after subdiaconate (contrary argument 1). -/
theorem the_decretals_command_of_separation_implies_invalidity_under_the_premise_protecting_a_valid_marriage
    (E : Type)
    (attemptedMarriage : E)
    (separationRequired valid : E → Prop)
    (decretal : separationRequired attemptedMarriage)
    (protection : ∀ x, valid x → ¬ separationRequired x)
    : ¬ valid attemptedMarriage := fun h => protection attemptedMarriage h decretal

/-- ST Suppl. 53.3. Orders to which a vow is attached (contrary argument 2). -/
theorem an_attached_continence_vow_yields_a_marriage_prohibition_for_the_orders_to_which_it_is_attached
    (E : Type)
    (grade : E)
    (attachedVow barsMarriage : E → Prop)
    (historicalAttachment : attachedVow grade)
    (ruleForTheVow : ∀ x, attachedVow x → barsMarriage x)
    : ∃ x, attachedVow x ∧ barsMarriage x := ⟨grade, historicalAttachment, ruleForTheVow grade historicalAttachment⟩

inductive MarriageDiscipline where | eastern | western
inductive MarriageQuestionAfterSacredOrders where
  | newContract | earlierSpousesClaim (wifeConsented : Bool)
def authorAllowsAfterOrders : MarriageDiscipline → MarriageQuestionAfterSacredOrders → Bool
  | _, .newContract => false
  | .eastern, .earlierSpousesClaim _ => true
  | .western, .earlierSpousesClaim consented => !consented

theorem the_eastern_and_western_disciplines_in_the_text_differ_in_the_ordinary_use_of_an_earlier_marriage :
    (∀ place, authorAllowsAfterOrders place .newContract = false) ∧
    authorAllowsAfterOrders .eastern (.earlierSpousesClaim true) = true ∧
    authorAllowsAfterOrders .western (.earlierSpousesClaim true) = false ∧
    authorAllowsAfterOrders .western (.earlierSpousesClaim false) = true :=
  ⟨fun place => by cases place <;> rfl, rfl, rfl, rfl⟩

/-- ST Suppl. 53.3. The immediate acts of the two offices (reply 1). -/
theorem a_practical_conflict_of_acts_does_not_imply_opposition_of_the_two_sacraments_as_such
    (E : Type)
    (orders matrimony : E)
    (actsConflict opposedAsSacraments : E → E → Prop)
    (acts : actsConflict orders matrimony)
    (sacraments : ¬ opposedAsSacraments orders matrimony)
    : ¬ (∀ x y, actsConflict x y → opposedAsSacraments x y) := fun h => sacraments (h orders matrimony acts)

/-- ST Suppl. 53.3. Correcting the premise about the East (reply 2). -/
theorem the_historical_rule_against_a_new_contract_is_shared_despite_a_difference_in_whether_an_attached_vow_is_presumed
    (E : Type)
    (eastern western : E)
    (barsNewContract attachedVow : E → Prop)
    (agreements : barsNewContract eastern ∧ barsNewContract western)
    (differentGround : ¬ attachedVow eastern ∧ attachedVow western)
    : (∃ x, barsNewContract x ∧ ¬ attachedVow x) ∧ (∃ x, barsNewContract x ∧ attachedVow x) := ⟨⟨eastern, agreements.1, differentGround.1⟩, ⟨western, agreements.2, differentGround.2⟩⟩

/-- ST Suppl. 53.3. An alternative mode of signification (reply 3). -/
theorem the_existence_of_a_higher_ranking_ministerial_sign_blocks_the_claim_that_marriage_is_the_only_available_sign
    (E : Type)
    (ministry marriage : E)
    (signifiesChrist : E → Prop)
    (dignity : E → Nat)
    (ministerialSign : signifiesChrist ministry)
    (distinctRanking : dignity marriage < dignity ministry)
    : ∃ x, signifiesChrist x ∧ x ≠ marriage := ⟨ministry, ministerialSign, fun h => (Nat.ne_of_lt distinctRanking) (congrArg dignity h).symm⟩

/-- ST Suppl. 53.3. Exercise of minor orders and its consequences (reply 4). -/
theorem loss_of_the_exercise_of_a_minor_order_can_remove_the_associated_benefice_and_privilege_without_prohibiting_contracting_marriage
    (E : Type)
    (marriedCleric : E)
    (mayMarry mayExercise receivesBenefice retainsPrivilege : E → Prop)
    (minorOrder : mayMarry marriedCleric)
    (historicalPractice : ¬ mayExercise marriedCleric)
    (benefitRequirement : ∀ x, receivesBenefice x → mayExercise x)
    (privilegeRequirement : ∀ x, retainsPrivilege x → mayExercise x)
    : mayMarry marriedCleric ∧ ¬ receivesBenefice marriedCleric ∧ ¬ retainsPrivilege marriedCleric := ⟨minorOrder, fun h => historicalPractice (benefitRequirement marriedCleric h), fun h => historicalPractice (privilegeRequirement marriedCleric h)⟩

/-- ST Suppl. 53.4. The objector’s priority rule (objection 1). -/
theorem the_wifes_right_would_be_prejudiced_only_if_a_stronger_spiritual_bond_extinguished_her_side_of_an_earlier_obligation
    (E : Type)
    (wife : E)
    (existingClaim receivesPrejudice : E → Prop)
    (canRequire : E → Prop)
    (right : existingClaim wife)
    (allegedPriority : ¬ canRequire wife)
    (loss : ∀ x, existingClaim x → ¬ canRequire x → receivesPrejudice x)
    : receivesPrejudice wife := loss wife right allegedPriority

/-- ST Suppl. 53.4. What unilateral loss of the earlier claim would entail (objection 2). -/
theorem exclusive_marriage_and_a_vow_imposed_on_both_without_consent_would_find_the_wife_with_no_permitted_alternative
    (E : Type)
    (wife : E)
    (canRemarry canExerciseEarlierRight : E → Prop)
    (whileHeLives : ¬ canRemarry wife)
    (allegedEffect : ¬ canExerciseEarlierRight wife)
    : ¬ (canRemarry wife ∨ canExerciseEarlierRight wife) := fun h => h.elim whileHeLives allegedEffect

/-- ST Suppl. 53.4. Prayer and temporary abstention (objection 3). -/
theorem a_temporary_period_of_ministry_requiring_abstinence_can_present_the_same_issue_of_spousal_consent_as_time_reserved_for_prayer
    (E : Type)
    (prayer ministry : E)
    (requiresTemporaryAbstention needsConsent : E → Prop)
    (paulineCase : requiresTemporaryAbstention prayer ∧ needsConsent prayer)
    (easternMinistry : requiresTemporaryAbstention ministry)
    (parallel : ∀ x y, requiresTemporaryAbstention x → needsConsent x → requiresTemporaryAbstention y → needsConsent y)
    : needsConsent ministry := parallel prayer ministry paulineCase.1 paulineCase.2 easternMinistry

/-- ST Suppl. 53.4. The proposed symmetry for surviving spouses (objection 4). -/
theorem symmetry_of_remarriage_restrictions_would_make_a_husbands_ordination_bind_his_surviving_wife
    (E : Type)
    (priest widow : E)
    (barredFromNewMarriage : E → Prop)
    (ruleForPriest : barredFromNewMarriage priest)
    (noUnilateralLoss : ¬ barredFromNewMarriage widow)
    : ¬ (barredFromNewMarriage priest → barredFromNewMarriage widow) := fun h => noUnilateralLoss (h ruleForPriest)

/-- ST Suppl. 53.4. Reciprocal opposition or different causal orders (objection 5). -/
theorem symmetry_of_impediment_would_make_a_prior_marriage_nullify_later_orders
    (E : Type)
    (marriage orders : E)
    (barsSubsequent : E → E → Prop)
    (oneDirection : barsSubsequent orders marriage)
    (proposedSymmetry : ∀ x y, barsSubsequent x y → barsSubsequent y x)
    : barsSubsequent marriage orders := proposedSymmetry orders marriage oneDirection

/-- ST Suppl. 53.4. Profession after a spouse’s death or consent (contrary argument 1). -/
theorem the_precedent_of_religious_profession_compares_the_cases_of_a_deceased_or_consenting_spouse
    (E : Type)
    (profession orders : E)
    (vowsContinence allowedInTheseCases : E → Prop)
    (professionCase : vowsContinence profession ∧ allowedInTheseCases profession)
    (ordersCase : vowsContinence orders)
    (parallel : ∀ x y, vowsContinence x → allowedInTheseCases x → vowsContinence y → allowedInTheseCases y)
    : allowedInTheseCases orders := parallel profession orders professionCase.1 professionCase.2 ordersCase

/-- ST Suppl. 53.4. The comparison with later service (contrary argument 2). -/
theorem later_service_to_another_person_and_divine_service_in_orders_are_compared_without_erasing_the_prior_marriage
    (E : Type)
    (civilService orders : E)
    (service mayFollowMarriage : E → Prop)
    (civilExample : service civilService ∧ mayFollowMarriage civilService)
    (ordersExample : service orders)
    (comparison : ∀ x y, service x → mayFollowMarriage x → service y → mayFollowMarriage y)
    : mayFollowMarriage orders := comparison civilService orders civilExample.1 civilExample.2 ordersExample

/-- ST Suppl. 53.4. Whose right has been surrendered? (reply 1). -/
theorem the_ordinands_waiver_of_his_own_claim_does_not_forfeit_the_prior_claim_held_by_his_spouse
    (E : Type)
    (ordinand wife : E)
    (mayRequest owesResponse : E → Prop)
    (ownWaiver : ¬ mayRequest ordinand)
    (protectedOther : mayRequest wife)
    (priorClaim : ∀ x, mayRequest x → owesResponse ordinand)
    : ¬ mayRequest ordinand ∧ owesResponse ordinand := ⟨ownWaiver, priorClaim wife protectedOther⟩

/-- ST Suppl. 53.4. Knowing consent and the scope of the resulting commitment (reply 2). -/
theorem knowing_consent_to_the_solemn_undertaking_and_its_absence_have_different_consequences_for_the_spouse
    (E : Type)
    (consenting unknowing : E)
    (undertakesContinence mustEnterReligion : E → Prop)
    (consentCase : undertakesContinence consenting ∧ ¬ mustEnterReligion consenting)
    (absentConsent : ¬ undertakesContinence unknowing)
    : (∃ x, undertakesContinence x ∧ ¬ mustEnterReligion x) ∧ (∃ x, ¬ undertakesContinence x) := ⟨⟨consenting, consentCase⟩, ⟨unknowing, absentConsent⟩⟩

/-- ST Suppl. 53.4. The more probable position on the Eastern case (reply 3). -/
theorem a_ministerial_interval_that_would_deprive_a_spouse_of_an_existing_claim_gives_a_reason_to_require_her_consent_even_in_the_east
    (E : Type)
    (interval : E)
    (interruptsClaim consentObtained lawfullyDeprives : E → Prop)
    (ministry : interruptsClaim interval)
    (noConsent : ¬ consentObtained interval)
    (rights : ∀ x, interruptsClaim x → lawfullyDeprives x → consentObtained x)
    : ¬ lawfullyDeprives interval := fun h => noConsent (rights interval ministry h)

/-- ST Suppl. 53.4. The reported discipline concerning a priest’s widow (reply 4). -/
theorem the_widows_restriction_is_attributed_to_her_consent_and_is_absent_in_the_case_of_an_unilateral_ordination
    (E : Type)
    (consenting unconsenting : E)
    (consentGiven restrictedAsWidow : E → Prop)
    (differentActs : consentGiven consenting ∧ ¬ consentGiven unconsenting)
    (reportedRule : ∀ x, restrictedAsWidow x ↔ consentGiven x)
    : restrictedAsWidow consenting ∧ ¬ restrictedAsWidow unconsenting := ⟨(reportedRule consenting).mpr differentActs.1, fun h => differentActs.2 ((reportedRule unconsenting).mp h)⟩

/-- ST Suppl. 53.4. Different constitutive causes (reply 5). -/
theorem an_obstacle_to_human_consent_can_prevent_a_marriage_without_preventing_a_character_with_a_distinct_sacramental_cause
    (E : Type)
    (earlierOrder earlierMarriage : E)
    (canConsentToNewUnion newMarriage receivesCharacter : E → Prop)
    (capacity : ¬ canConsentToNewUnion earlierOrder)
    (maritalCause : ∀ x, newMarriage x → canConsentToNewUnion x)
    (sacramentalAction : receivesCharacter earlierMarriage)
    : ¬ newMarriage earlierOrder ∧ receivesCharacter earlierMarriage := ⟨fun h => capacity (maritalCause earlierOrder h), sacramentalAction⟩

end Aquinas.Supplement
