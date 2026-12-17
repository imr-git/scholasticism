import Scholasticism.Aquinas.SupplementServitudeAndMaritalChoice

namespace Aquinas.Supplement

/-- ST Suppl. 52.3. Intending an injury and producing it (objection 1). -/
theorem avoiding_the_spouses_obligations_by_a_self_sale_would_make_it_void_if_the_new_claim_displaced_every_earlier_claim
    (E : Type)
    (sale : E)
    (prejudices intendedFraud voidTransaction : E → Prop)
    (intent : intendedFraud sale)
    (injury : ∀ x, intendedFraud x → prejudices x)
    (equitableRule : ∀ x, prejudices x → voidTransaction x)
    : voidTransaction sale := equitableRule sale (injury sale intent)

/-- ST Suppl. 52.3. Two favored claims and a disfavored condition (objection 2). -/
theorem the_preference_for_marriage_and_freedom_annuls_the_whole_sale_only_on_an_unrestricted_rule_for_competing_claims
    (E : Type)
    (marriage freedom sale : E)
    (favored opposed : E → Prop)
    (voidTransaction : E → Prop)
    (favor : favored marriage ∧ favored freedom)
    (conflict : opposed sale)
    (priority : ∀ x y z, favored x → favored y → opposed z → voidTransaction z)
    : voidTransaction sale := priority marriage freedom sale favor.1 favor.2 conflict

/-- ST Suppl. 52.3. Symmetry of authority (objection 3). -/
theorem a_symmetric_rule_of_household_competence_would_extend_the_wifes_incapacity_to_the_husband
    (E : Type)
    (husband wife : E)
    (canMakeTransfer : E → Prop)
    (wifeRestricted : ¬ canMakeTransfer wife)
    (undifferentiatedEquality : canMakeTransfer husband ↔ canMakeTransfer wife)
    : ¬ canMakeTransfer husband := fun h => wifeRestricted (undifferentiatedEquality.mp h)

/-- ST Suppl. 52.3. Beginning and persistence (objection 4). -/
theorem a_hindrance_to_forming_a_union_would_dissolve_it_only_on_a_rule_identifying_prevention_with_destruction
    (E : Type)
    (laterStatus : E)
    (blocksFormation dissolvesExisting : E → Prop)
    (initialObstacle : blocksFormation laterStatus)
    (proposedTransfer : ∀ x, blocksFormation x → dissolvesExisting x)
    : dissolvesExisting laterStatus := proposedTransfer laterStatus initialObstacle

/-- ST Suppl. 52.3. The extent of a right held before transfer (contrary argument 1). -/
theorem the_self_disposal_argument_applies_only_to_a_right_actually_held_by_the_transferor
    (E : Type)
    (externalService existingMaritalObligation : E)
    (atOwnDisposal transferable : E → Prop)
    (freeService : atOwnDisposal externalService)
    (priorClaim : ¬ atOwnDisposal existingMaritalObligation)
    (propertyRule : ∀ r, atOwnDisposal r → transferable r)
    : transferable externalService ∧ ¬ atOwnDisposal existingMaritalObligation := ⟨propertyRule externalService freeService, priorClaim⟩

/-- ST Suppl. 52.3. Two permissions in different domains (contrary argument 2). -/
theorem the_comparison_with_marriage_without_the_enslavers_permission_presupposes_reciprocal_independence_in_the_two_named_domains
    (E : Type)
    (enteringMarriage promisingService : E)
    (independentOfOtherConsent : E → Prop)
    (formerResult : independentOfOtherConsent enteringMarriage)
    (analogy : independentOfOtherConsent enteringMarriage → independentOfOtherConsent promisingService)
    : independentOfOtherConsent enteringMarriage ∧ independentOfOtherConsent promisingService := ⟨formerResult, analogy formerResult⟩

/-- ST Suppl. 52.3. A fraud cannot create rights against the spouse (reply 1). -/
theorem a_husbands_fraudulent_self_sale_can_cost_him_freedom_without_conferring_a_right_to_withhold_what_is_already_owed
    (E : Type)
    (husband : E)
    (losesFreedom stillOwes releasedFromDuty : E → Prop)
    (loss : losesFreedom husband)
    (priorMarriage : stillOwes husband)
    (exclusivity : ∀ x, releasedFromDuty x → ¬ stillOwes x)
    : losesFreedom husband ∧ ¬ releasedFromDuty husband := ⟨loss, fun h => exclusivity husband h priorMarriage⟩

/-- ST Suppl. 52.3. Priority at the point of collision (reply 2). -/
theorem a_conflicting_command_is_defeated_at_the_existing_marital_duty_without_cancelling_every_other_service
    (E : Type)
    (marital ordinaryService : E)
    (dueToSpouse serviceOrdered mustComply : E → Prop)
    (collision : dueToSpouse marital ∧ serviceOrdered marital)
    (unrelated : serviceOrdered ordinaryService ∧ ¬ dueToSpouse ordinaryService)
    (priority : ∀ x, dueToSpouse x → serviceOrdered x → ¬ mustComply x)
    : ¬ mustComply marital ∧ (∃ x, serviceOrdered x ∧ ¬ dueToSpouse x) := ⟨priority marital collision.1 collision.2, ⟨ordinaryService, unrelated⟩⟩

/-- ST Suppl. 52.3. An expressly unequal household rule (reply 3). -/
theorem the_sources_reciprocal_marital_right_and_its_asymmetric_rule_for_domestic_administration_have_different_subject_matter
    (E : Type)
    (marriageAct management : E)
    (symmetric subjectToHouseholdHierarchy : E → Prop)
    (joint : symmetric marriageAct ∧ ¬ subjectToHouseholdHierarchy marriageAct)
    (household : subjectToHouseholdHierarchy management ∧ ¬ symmetric management)
    : (∃ x, symmetric x ∧ ¬ subjectToHouseholdHierarchy x) ∧ (∃ x, subjectToHouseholdHierarchy x ∧ ¬ symmetric x) := ⟨⟨marriageAct, joint⟩, ⟨management, household⟩⟩

/-- ST Suppl. 52.3. A hindrance to beginning and a hindrance to continuing (reply 4). -/
theorem a_condition_which_prevents_the_start_of_a_lifelong_bond_need_not_terminate_one_already_formed
    (E : Type)
    (bond : E)
    (blockedAtFormation validAtFormation persistsAfterLaterStatus : E → Prop)
    (persistentBond : validAtFormation bond ∧ persistsAfterLaterStatus bond)
    (earlierCase : blockedAtFormation bond)
    : (∃ x, blockedAtFormation x ∧ persistsAfterLaterStatus x) ∧ ¬ (∀ x, blockedAtFormation x → ¬ persistsAfterLaterStatus x) := ⟨⟨bond, earlierCase, persistentBond.2⟩, fun h => h bond earlierCase persistentBond.2⟩

/-- ST Suppl. 52.4. Denomination from the allegedly more dignified cause (objection 1). -/
theorem paternal_rank_transfers_to_the_childs_civil_condition_only_if_every_relevant_denominating_feature_follows_rank
    (E : Type)
    (father mother : E)
    (rank : E → Nat)
    (follows : E → Prop)
    (historicalPremise : rank mother < rank father)
    (namingRule : ∀ x y, rank x < rank y → follows y)
    : follows father := namingRule mother father historicalPremise

/-- ST Suppl. 52.4. Form as the source of specific being (objection 2). -/
theorem the_objection_from_form_requires_a_rule_that_a_formal_principle_determines_civil_condition
    (E : Type)
    (father mother : E)
    (givesForm givesMatter determinesCivilCondition : E → Prop)
    (historicalBiology : givesForm father ∧ givesMatter mother)
    (transfer : ∀ x, givesForm x → determinesCivilCondition x)
    : determinesCivilCondition father ∧ givesMatter mother := ⟨transfer father historicalBiology.1, historicalBiology.2⟩

/-- ST Suppl. 52.4. What resemblance would have to establish (objection 3). -/
theorem the_sex_specific_inference_from_resemblance_depends_on_transferring_each_comparison_to_legal_status
    (E : Type)
    (son daughter father mother : E)
    (resembles takesStatusFrom : E → E → Prop)
    (hypotheses : resembles son father ∧ resembles daughter mother)
    (transfer : ∀ x y, resembles x y → takesStatusFrom x y)
    : takesStatusFrom son father ∧ takesStatusFrom daughter mother := ⟨transfer son father hypotheses.1, transfer daughter mother hypotheses.2⟩

/-- ST Suppl. 52.4. Genealogical naming in Scripture (objection 4). -/
theorem scriptural_genealogical_naming_establishes_a_civil_rule_only_if_both_practices_follow_the_same_parent
    (E : Type)
    (father : E)
    (namedInGenealogy givesCivilCondition : E → Prop)
    (naming : namedInGenealogy father)
    (parallel : ∀ x, namedInGenealogy x → givesCivilCondition x)
    : givesCivilCondition father := parallel father naming

/-- ST Suppl. 52.4. Sowing on another person’s land (contrary argument 1). -/
theorem the_analogy_of_a_crop_sown_on_anothers_land_needs_an_explicit_mapping_between_two_claims
    (E : Type)
    (landHolder mother : E)
    (propertyRuleSource providesCivilStatus : E → Prop)
    (cropAnalogy : propertyRuleSource landHolder)
    (comparison : propertyRuleSource landHolder → providesCivilStatus mother)
    : providesCivilStatus mother := comparison cropAnalogy

/-- ST Suppl. 52.4. The reported resemblance of hybrids (contrary argument 2). -/
theorem the_mule_comparison_can_support_a_maternal_civil_rule_only_with_an_added_cross_kind_analogy
    (E : Type)
    (offspring humanChild : E)
    (resemblesDam takesMothersCivilCondition : E → Prop)
    (reportedObservation : resemblesDam offspring)
    (comparison : resemblesDam offspring → takesMothersCivilCondition humanChild)
    : takesMothersCivilCondition humanChild := comparison reportedObservation

inductive DescentRegime where
  | maternalCivilLaw | moreOnerousCustom

inductive PaternalServitude where
  | free | countedByCustom | superveningWithoutWifesConsent

def attributedServileCondition : DescentRegime → Bool → PaternalServitude → Bool
  | .maternalCivilLaw, motherEnslaved, _ => motherEnslaved
  | .moreOnerousCustom, true, _ => true
  | .moreOnerousCustom, false, .countedByCustom => true
  | .moreOnerousCustom, false, _ => false

theorem the_two_historical_status_regimes_agree_for_an_enslaved_mother_but_differ_for_prior_paternal_servitude :
    (∀ regime father, attributedServileCondition regime true father = true) ∧
    attributedServileCondition .maternalCivilLaw false .countedByCustom = false ∧
    attributedServileCondition .moreOnerousCustom false .countedByCustom = true ∧
    attributedServileCondition .moreOnerousCustom false .superveningWithoutWifesConsent = false := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro regime father
  cases regime <;> rfl

inductive HistoricalCompetingClaim where
  | noChild | oneChild | severalChildren
inductive HistoricalResolution where
  | noAssignment | oneClaimantCompensatesOther | divideChildrenBetweenClaimants
def reportedResolution : HistoricalCompetingClaim → HistoricalResolution
  | .noChild => .noAssignment
  | .oneChild => .oneClaimantCompensatesOther
  | .severalChildren => .divideChildrenBetweenClaimants

theorem compensation_in_the_single_child_case_and_division_in_the_plural_case_are_different_customary_resolutions :
    reportedResolution .oneChild = .oneClaimantCompensatesOther ∧
    reportedResolution .severalChildren = .divideChildrenBetweenClaimants ∧
    reportedResolution .oneChild ≠ reportedResolution .severalChildren :=
  ⟨rfl, rfl, fun h => by cases h⟩

/-- ST Suppl. 52.4. The ground of the disputed denomination (reply 1). -/
theorem the_author_treats_bodily_status_as_a_different_basis_of_attribution_from_dignity_in_generation
    (E : Type)
    (father mother : E)
    (higherRank bodilySource givesCivilStatus : E → Prop)
    (claims : higherRank father ∧ bodilySource mother)
    (rule : ∀ x, bodilySource x → givesCivilStatus x)
    : higherRank father ∧ givesCivilStatus mother := ⟨claims.1, rule mother claims.2⟩

/-- ST Suppl. 52.4. Specific being and material attributes (reply 2). -/
theorem the_authors_hylomorphic_premises_route_specific_and_material_features_through_distinct_principles
    (E F : Type)
    (father mother : E)
    (specificFeature materialCondition : F)
    (derivesFrom : F → E → Prop)
    (formalSource materialSource : E → Prop)
    (parentalAssignment : formalSource father ∧ materialSource mother)
    (formRule : ∀ x, formalSource x → derivesFrom specificFeature x)
    (matterRule : ∀ x, materialSource x → derivesFrom materialCondition x)
    : derivesFrom specificFeature father ∧ derivesFrom materialCondition mother := ⟨formRule father parentalAssignment.1, matterRule mother parentalAssignment.2⟩

/-- ST Suppl. 52.4. The limited reach of the observed resemblance (reply 3). -/
theorem a_formal_resemblance_can_hold_together_with_a_different_parent_for_civil_condition
    (E : Type)
    (father mother : E)
    (resemblesInForm givesCivilStatus : E → Prop)
    (formalResemblance : resemblesInForm father)
    (bodilyRule : givesCivilStatus mother)
    (distinct : ¬ givesCivilStatus father)
    : givesCivilStatus mother ∧ ¬ (∀ x, resemblesInForm x → givesCivilStatus x) := ⟨bodilyRule, fun h => distinct (h father formalResemblance)⟩

/-- ST Suppl. 52.4. Why a genealogy may name the father (reply 4). -/
theorem the_social_honor_explaining_genealogical_naming_and_the_status_rule_can_point_to_different_parents
    (E : Type)
    (father mother : E)
    (honorSource namedInGenealogy transmitsCivilStatus : E → Prop)
    (paternalHonors : honorSource father)
    (reasonForNaming : ∀ x, honorSource x → namedInGenealogy x)
    (civilDetermination : transmitsCivilStatus mother ∧ ¬ transmitsCivilStatus father)
    : namedInGenealogy father ∧ transmitsCivilStatus mother ∧ ¬ (∀ x, namedInGenealogy x → transmitsCivilStatus x) := ⟨reasonForNaming father paternalHonors, civilDetermination.1, fun h => civilDetermination.2 (h father (reasonForNaming father paternalHonors))⟩

end Aquinas.Supplement
