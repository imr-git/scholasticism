import Scholasticism.Aquinas.SupplementConversionAndSharedLife

namespace Aquinas.Supplement

/-- ST Suppl. 59.5. The argument from the first true marriage (objection 1). -/
theorem the_original_wifes_living_bond_excludes_a_new_marriage_if_the_first_bond_is_assumed_unconditionally_permanent
    (E : Type)
    (marriage : E)
    (originallyTrue continues newMarriage : E → Prop)
    (original : originallyTrue marriage)
    (supposedPermanence : ∀ x, originallyTrue x → continues x)
    (exclusivity : ∀ x, continues x → ¬ newMarriage x)
    : ¬ newMarriage marriage := exclusivity marriage (supposedPermanence marriage original)

/-- ST Suppl. 59.5. Release from an obstacle and actual dissolution (objection 2). -/
theorem if_a_later_offense_cannot_destroy_a_bond_it_does_not_follow_without_an_extra_premise_that_it_cannot_remove_an_obstacle_to_future_remarriage
    (E : Type)
    (act : E)
    (dissolvesBond allowsNewMarriage : E → Prop)
    (noImmediateDissolution : ¬ dissolvesBond act)
    (assumedIdentity : ∀ x, allowsNewMarriage x → dissolvesBond x)
    : ¬ allowsNewMarriage act := fun h => noImmediateDissolution (assumedIdentity act h)

/-- ST Suppl. 59.5. The claimed consequence of marital equality (objection 3). -/
theorem a_symmetric_bond_excludes_unequal_further_permissions_only_if_holding_the_bond_is_their_only_source
    (E : Type)
    (convert spouse : E)
    (permittedNewUnion : E → Prop)
    (otherParty : ¬ permittedNewUnion spouse)
    (symmetricPermission : permittedNewUnion convert → permittedNewUnion spouse)
    : ¬ permittedNewUnion convert := fun h => otherParty (symmetricPermission h)

/-- ST Suppl. 59.5. A spouse might later convert (objection 4). -/
theorem the_objection_from_a_more_favored_vow_requires_the_vow_and_new_marriage_to_stand_under_the_same_conditions
    (E : Type)
    (vow newUnion : E)
    (favored : E → Nat)
    (permitted : E → Prop)
    (ranking : favored newUnion < favored vow)
    (vowCase : ¬ permitted vow)
    (transfer : ∀ x y, favored x < favored y → permitted x → permitted y)
    : ¬ permitted newUnion := fun h => vowCase (transfer newUnion vow ranking h)

/-- ST Suppl. 59.5. A son later recovering his inheritance (objection 5). -/
theorem restoration_of_an_inheritance_yields_restoration_of_the_former_marriage_only_if_the_two_underlying_bonds_persist_alike
    (E : Type)
    (inheritance marriage : E)
    (restoredAfterConversion : E → Prop)
    (exampleCase : restoredAfterConversion inheritance)
    (analogy : restoredAfterConversion inheritance → restoredAfterConversion marriage)
    : restoredAfterConversion marriage := analogy exampleCase

/-- ST Suppl. 59.5. The status of the first bond (contrary argument 1). -/
theorem lack_of_ratification_makes_dissolution_possible_under_the_contrarys_rule_without_by_itself_marking_the_bond_as_already_dissolved
    (E : Type)
    (marriage : E)
    (ratified canBeDissolved : E → Prop)
    (priorCase : ¬ ratified marriage)
    (rule : ∀ x, ¬ ratified x → canBeDissolved x)
    : canBeDissolved marriage := rule marriage priorCase

/-- ST Suppl. 59.5. The consequence of closing both routes (contrary argument 2). -/
theorem when_both_shared_life_and_a_new_union_are_excluded_the_remaining_alternative_in_the_contrary_is_continence
    (cohabit newUnion continence : Prop)
    (notTogether : ¬ cohabit)
    (noNewUnion : ¬ newUnion)
    (alternatives : cohabit ∨ newUnion ∨ continence)
    : continence := alternatives.elim (fun h => False.elim (notTogether h)) (fun hs => hs.elim (fun h => False.elim (noNewUnion h)) id)

inductive PaulineCaseEvent where
  | peacefulDeparture | hostileDeparture | otherConvertsBeforeNewMarriage | qualifyingNewMarriage
structure PaulineBondAssessment where
  earlierBondRemains : Bool
  freeToContractElsewhere : Bool
  resumeEarlierUnion : Bool
def paulineAssessment : PaulineCaseEvent → PaulineBondAssessment
  | .peacefulDeparture => ⟨true, false, false⟩
  | .hostileDeparture => ⟨true, true, false⟩
  | .otherConvertsBeforeNewMarriage => ⟨true, false, true⟩
  | .qualifyingNewMarriage => ⟨false, false, false⟩
theorem opportunity_to_remarry_and_termination_of_the_first_bond_arise_at_different_stages_of_the_pauline_case :
    (paulineAssessment .peacefulDeparture).earlierBondRemains = true ∧
    (paulineAssessment .peacefulDeparture).freeToContractElsewhere = false ∧
    paulineAssessment .hostileDeparture = ⟨true, true, false⟩ ∧
    paulineAssessment .otherConvertsBeforeNewMarriage = ⟨true, false, true⟩ ∧
    (paulineAssessment .qualifyingNewMarriage).earlierBondRemains = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ST Suppl. 59.5. Unequal firmness of the two bonds (reply 1). -/
theorem the_sources_priority_rule_applies_to_a_stronger_bond_only_where_the_two_bonds_conflict
    (E : Type)
    (first later : E)
    (strength : E → Nat)
    (incompatible displaces : E → E → Prop)
    (ranking : strength first < strength later)
    (clash : incompatible later first)
    (priority : ∀ x y, strength y < strength x → incompatible x y → displaces x y)
    : displaces later first := priority later first ranking clash

/-- ST Suppl. 59.5. A symmetric bond and a personal consequence (reply 3). -/
theorem a_bond_ended_for_both_parties_is_compatible_with_a_separate_penalty_affecting_only_one
    (E : Type)
    (first second : E)
    (stillHeldByOriginalBond separatePenalty : E → Prop)
    (bondGone : ¬ stillHeldByOriginalBond first ∧ ¬ stillHeldByOriginalBond second)
    (penalty : separatePenalty second)
    (clearFirst : ¬ separatePenalty first)
    : (¬ stillHeldByOriginalBond first ∧ ¬ stillHeldByOriginalBond second) ∧ (separatePenalty second ∧ ¬ separatePenalty first) := ⟨bondGone, penalty, clearFirst⟩

/-- ST Suppl. 59.5. The timing of a request and a subsequent vow (reply 4). -/
theorem absence_of_a_reasonable_hope_and_a_prior_request_are_both_required_for_the_allowed_course_toward_orders_in_this_reply
    (E : Type)
    (caseAtIssue : E)
    (hope priorRequest mayEnterOrders : E → Prop)
    (noHope : ¬ hope caseAtIssue)
    (asked : priorRequest caseAtIssue)
    (rule : ∀ x, ¬ hope x → priorRequest x → mayEnterOrders x)
    : mayEnterOrders caseAtIssue := rule caseAtIssue noHope asked

/-- ST Suppl. 59.5. Paternity and marriage as different grounds (reply 5). -/
theorem paternity_surviving_a_worship_difference_and_a_marriage_dissolved_on_the_specified_event_cannot_support_a_uniform_restoration_rule
    (E : Type)
    (paternity marriage : E)
    (remains : E → Prop)
    (first : remains paternity)
    (second : ¬ remains marriage)
    : paternity ≠ marriage := fun h => second (h ▸ first)

/-- ST Suppl. 59.6. Ranking the two offenses (objection 1). -/
theorem a_more_direct_offense_against_one_matrimonial_end_transfers_a_power_to_dissolve_only_if_all_ends_rank_the_same_way
    (E : Type)
    (adultery lossOfFaith : E)
    (directness : E → Nat)
    (canDissolve : E → Prop)
    (ranking : directness lossOfFaith < directness adultery)
    (precedingCase : canDissolve lossOfFaith)
    (inference : ∀ x y, directness x < directness y → canDissolve x → canDissolve y)
    : canDissolve adultery := inference lossOfFaith adultery ranking precedingCase

/-- ST Suppl. 59.6. One term applied at different distances (objection 2). -/
theorem an_analogical_name_extends_the_same_effect_to_every_sin_only_if_the_name_is_used_univocally_for_that_effect
    (E : Type)
    (wrong lossOfFaith : E)
    (namedSpiritualFornication canDissolve : E → Prop)
    (sharedName : namedSpiritualFornication wrong ∧ namedSpiritualFornication lossOfFaith)
    (exampleCase : canDissolve lossOfFaith)
    (uniformRule : ∀ x y, namedSpiritualFornication x → namedSpiritualFornication y → canDissolve x → canDissolve y)
    : canDissolve wrong := uniformRule lossOfFaith wrong sharedName.2 sharedName.1 exampleCase

/-- ST Suppl. 59.6. The right hand and eye in Matthew 5 (objection 3). -/
theorem the_gloss_on_a_stumbling_block_reaches_separation_for_every_fault_only_if_every_fault_is_a_sufficient_danger_to_the_spouse
    (E : Type)
    (fault : E)
    (occasionsGraveDanger permitsWithdrawal : E → Prop)
    (assumedDanger : occasionsGraveDanger fault)
    (interpretiveRule : ∀ x, occasionsGraveDanger x → permitsWithdrawal x)
    : permitsWithdrawal fault := interpretiveRule fault assumedDanger

/-- ST Suppl. 59.6. Avarice in Ephesians 5 (objection 4). -/
theorem calling_avarice_idolatry_transfers_the_marital_result_only_if_the_same_feature_explains_it_in_both
    (E : Type)
    (avarice idolatry : E)
    (calledIdolatry permitsSeparation : E → Prop)
    (paulineTerms : calledIdolatry avarice ∧ calledIdolatry idolatry)
    (earlier : permitsSeparation idolatry)
    (univocal : ∀ x y, calledIdolatry x → calledIdolatry y → permitsSeparation x → permitsSeparation y)
    : permitsSeparation avarice := univocal idolatry avarice paulineTerms.2 paulineTerms.1 earlier

/-- ST Suppl. 59.6. The Master’s actual wording (objection 5). -/
theorem lombards_broader_wording_supports_the_objection_only_if_it_is_read_as_applying_to_an_existing_marriage
    (E : Type)
    (passage : E)
    (speaksOfLaterWrong appliesToEstablishedMarriage permitsRelease : E → Prop)
    (wording : speaksOfLaterWrong passage)
    (proposedScope : appliesToEstablishedMarriage passage)
    (interpretiveInference : ∀ x, speaksOfLaterWrong x → appliesToEstablishedMarriage x → permitsRelease x)
    : permitsRelease passage := interpretiveInference passage wording proposedScope

/-- ST Suppl. 59.6. The exception in Matthew 5 (contrary argument 1). -/
theorem a_restrictive_reading_of_the_exceptive_clause_in_matthew_excludes_unrelated_faults_as_sufficient_ground
    (E : Type)
    (otherFault : E)
    (fallsUnderException mayDismiss : E → Prop)
    (outside : ¬ fallsUnderException otherFault)
    (reading : ∀ x, mayDismiss x → fallsUnderException x)
    : ¬ mayDismiss otherFault := fun h => outside (reading otherFault h)

/-- ST Suppl. 59.6. A consequence of extending the rule to every fault (contrary argument 2). -/
theorem a_rule_admitting_every_fault_would_make_every_faulty_household_eligible_for_separation
    (faultyHouseholds eligibleHouseholds commonThreshold : Nat)
    (frequentUnderComparison : commonThreshold < faultyHouseholds)
    (everyFaultCounts : faultyHouseholds ≤ eligibleHouseholds)
    : commonThreshold < eligibleHouseholds := Nat.lt_of_lt_of_le frequentUnderComparison everyFaultCounts

inductive MaritalOffenseAsClassified where | bodilyAdultery | persistingDisparity | otherOffense
def endsBondInArticle (ratified newMarriage : Bool) (ground : MaritalOffenseAsClassified) : Bool :=
  match ground with
  | .persistingDisparity => !ratified && newMarriage
  | .bodilyAdultery | .otherOffense => false
theorem a_ratified_bond_persists_while_the_nonratified_case_requires_persisting_disparity_and_an_actual_new_marriage :
    (∀ later ground, endsBondInArticle true later ground = false) ∧
    endsBondInArticle false false .persistingDisparity = false ∧
    endsBondInArticle false true .persistingDisparity = true ∧
    (∀ ratified later, endsBondInArticle ratified later .bodilyAdultery = false) := by
  refine ⟨?_, rfl, rfl, fun _ _ => rfl⟩
  intro later ground
  cases ground <;> rfl

/-- ST Suppl. 59.6. Different standings of marriage (reply 1). -/
theorem an_offenses_rank_against_marriage_as_a_natural_office_need_not_match_its_rank_against_the_marriage_as_sacrament
    (E : Type)
    (adultery unbelief : E)
    (againstNaturalOffice againstSacrament : E → Nat)
    (naturalOrder : againstNaturalOffice unbelief < againstNaturalOffice adultery)
    (sacramentalOrder : againstSacrament adultery < againstSacrament unbelief)
    : ¬ (∀ x y, againstNaturalOffice x < againstNaturalOffice y → againstSacrament x ≤ againstSacrament y) := fun h => (Nat.not_le_of_gt sacramentalOrder) (h unbelief adultery naturalOrder)

/-- ST Suppl. 59.6. Betrothal in faith in Hosea 2 (reply 2). -/
theorem a_broad_figurative_usage_of_fornication_does_not_imply_all_named_offenses_directly_oppose_the_initial_bond_of_faith
    (E : Type)
    (distant direct : E)
    (namedFiguratively directlyOpposesFaith : E → Prop)
    (usage : namedFiguratively distant ∧ ¬ directlyOpposesFaith distant)
    (primaryCase : directlyOpposesFaith direct)
    : (∃ x, directlyOpposesFaith x) ∧ ¬ (∀ x, namedFiguratively x → directlyOpposesFaith x) := ⟨⟨direct, primaryCase⟩, fun h => usage.2 (h distant usage.1)⟩

/-- ST Suppl. 59.6. How the gloss is restricted (reply 3). -/
theorem a_credible_and_serious_occasion_of_harm_can_ground_temporary_withdrawal_on_the_authors_reading
    (E : Type)
    (relationship : E)
    (graveOccasion reasonablyFeared mayWithdraw : E → Prop)
    (risk : graveOccasion relationship ∧ reasonablyFeared relationship)
    (rule : ∀ x, graveOccasion x → reasonablyFeared x → mayWithdraw x)
    : mayWithdraw relationship := rule relationship risk.1 risk.2

/-- ST Suppl. 59.6. Identifying the respect of a metaphor (reply 4). -/
theorem shared_service_to_a_creature_does_not_place_avarice_in_the_same_faculty_as_the_intellectual_defect_named_in_unbelief
    (E : Type)
    (avarice idolatry : E)
    (servesCreature intellectualDefect : E → Prop)
    (common : servesCreature avarice ∧ servesCreature idolatry)
    (respect : ¬ intellectualDefect avarice ∧ intellectualDefect idolatry)
    : (∃ x, servesCreature x ∧ intellectualDefect x) ∧ (∃ x, servesCreature x ∧ ¬ intellectualDefect x) := ⟨⟨idolatry, common.2, respect.2⟩, ⟨avarice, common.1, respect.1⟩⟩

/-- ST Suppl. 59.6. The proposed restriction of Lombard’s text (reply 5). -/
theorem a_later_ground_that_ends_betrothal_does_not_by_that_fact_dissolve_an_existing_marriage
    (E : Type)
    (fault : E)
    (breaksPromise dissolvesMarriage : E → Prop)
    (underLimitedReading : breaksPromise fault ∧ ¬ dissolvesMarriage fault)
    : ¬ (∀ x, breaksPromise x → dissolvesMarriage x) := fun h => underLimitedReading.2 (h fault underLimitedReading.1)

end Aquinas.Supplement
