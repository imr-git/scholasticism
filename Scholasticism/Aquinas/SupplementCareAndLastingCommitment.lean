import Scholasticism.Aquinas.SupplementWeddingSeasons

namespace Aquinas.Supplement

/-- ST Suppl. 65.3. The list in Acts 15 (objection 1). -/
theorem membership_in_a_list_containing_ceremonial_rules_does_not_make_every_item_ceremonial
    (E : Type)
    (first second : E)
    (appearsInActs ceremonial : E → Prop)
    (mixedList : appearsInActs first ∧ ceremonial first)
    (exceptionItem : appearsInActs second ∧ ¬ ceremonial second)
    : ¬ (∀ x, appearsInActs x → ceremonial x) ∧ (∃ x, appearsInActs x ∧ ceremonial x) := ⟨fun h => exceptionItem.2 (h second exceptionItem.1), ⟨first, mixedList⟩⟩

/-- ST Suppl. 65.3. Cicero and a historical statute (objection 2). -/
theorem omission_from_positive_law_proves_conformity_to_natural_law_only_if_all_positive_laws_faithfully_enforce_every_natural_prohibition
    (E : Type)
    (act : E)
    (legislativelyProhibited contraryToNaturalLaw : E → Prop)
    (omission : ¬ legislativelyProhibited act)
    (proposedCompleteness : ∀ x, contraryToNaturalLaw x → legislativelyProhibited x)
    : ¬ contraryToNaturalLaw act := fun h => omission (proposedCompleteness act h)

/-- ST Suppl. 65.3. A temporal limitation on the proposed union (objection 3). -/
theorem permission_for_commitment_of_long_duration_does_not_imply_the_sufficiency_of_a_shorter_term_for_a_long_lasting_end
    (durationOfCare shortTerm : Nat)
    (tooShort : shortTerm < durationOfCare)
    : ¬ durationOfCare ≤ shortTerm := Nat.not_le_of_gt tooShort

/-- ST Suppl. 65.3. The objection from enslavement (objection 4). -/
theorem a_claim_confined_to_service_cannot_entail_a_private_right_over_every_use_of_the_person
    (E : Type)
    (claimant person : E)
    (historicalClaimOfService unlimitedClaim : E → E → Prop)
    (historicalRelation : historicalClaimOfService claimant person)
    (limit : ¬ unlimitedClaim claimant person)
    : ¬ (∀ x y, historicalClaimOfService x y → unlimitedClaim x y) := fun h => limit (h claimant person historicalRelation)

/-- ST Suppl. 65.3. A proposed transfer under 1 Corinthians 7 (objection 5). -/
theorem a_limited_marital_claim_is_not_transferable_to_an_act_that_defeats_the_purpose_limiting_that_claim
    (E : Type)
    (proposedAct : E)
    (withinMarriageScope transferable : E → Prop)
    (outsideScope : ¬ withinMarriageScope proposedAct)
    (scopeLimit : ∀ x, transferable x → withinMarriageScope x)
    : ¬ transferable proposedAct := fun h => outsideScope (scopeLimit proposedAct h)

/-- ST Suppl. 65.3. A premise about historical legal stigma (contrary argument 1). -/
theorem the_contrarys_inference_from_a_disability_of_children_to_a_judgment_of_the_adult_act_depends_on_a_contested_law_to_morality_premise
    (E : Type)
    (union : E)
    (legalDisadvantageOfChildren wrongInSource : E → Prop)
    (claimAboutLaw : legalDisadvantageOfChildren union)
    (objectToGround : ∀ x, legalDisadvantageOfChildren x → wrongInSource x)
    : wrongInSource union := objectToGround union claimAboutLaw

/-- ST Suppl. 65.3. The appeal to the necessity of marriage (contrary argument 2). -/
theorem the_argument_from_a_natural_institution_depends_on_its_claim_of_necessity_for_the_relevant_end
    (E : Type)
    (arrangement : E)
    (outsideInstitution meetsNecessaryConditionsForEnd : E → Prop)
    (outside : outsideInstitution arrangement)
    (necessityOfInstitution : ∀ x, outsideInstitution x → ¬ meetsNecessaryConditionsForEnd x)
    : ¬ meetsNecessaryConditionsForEnd arrangement := necessityOfInstitution arrangement outside

theorem a_shorter_commitment_cannot_cover_all_the_times_when_nurture_and_instruction_are_required
    (endOfCommitment endOfCare : Nat) (short : endOfCommitment < endOfCare) :
    ¬ (∀ t, t < endOfCare → t < endOfCommitment) := by
  intro coversEveryTime
  exact Nat.lt_irrefl endOfCommitment (coversEveryTime endOfCommitment short)

/-- ST Suppl. 65.3. Why the apostolic decree joins distinct items (reply 1). -/
theorem a_shared_pastoral_reason_for_listing_two_practices_is_compatible_with_different_underlying_norms
    (E : Type)
    (first second : E)
    (disputedBetweenCommunities ceremonial : E → Prop)
    (pastoralGround : disputedBetweenCommunities first ∧ disputedBetweenCommunities second)
    (unlikeGrounds : ceremonial first ∧ ¬ ceremonial second)
    : (disputedBetweenCommunities first ∧ disputedBetweenCommunities second) ∧ first ≠ second := ⟨pastoralGround, fun h => unlikeGrounds.2 (h ▸ unlikeGrounds.1)⟩

/-- ST Suppl. 65.3. The source’s judgment about the ancient statute (reply 2). -/
theorem a_historical_positive_enactment_can_exemplify_the_authors_claim_that_positive_judgment_departs_from_natural_reason
    (E : Type)
    (statute : E)
    (enacted conformsToNaturalReason : E → Prop)
    (sourceAssessment : enacted statute ∧ ¬ conformsToNaturalReason statute)
    : ¬ (∀ x, enacted x → conformsToNaturalReason x) := fun h => sourceAssessment.2 (h statute sourceAssessment.1)

/-- ST Suppl. 65.3. The restriction on the analogy with temporary transfer (reply 3). -/
theorem where_a_use_has_a_minimum_required_duration_the_permission_for_a_long_term_need_not_extend_to_a_short_one
    (needed long short : Nat)
    (adequate : needed ≤ long)
    (inadequate : short < needed)
    : needed ≤ long ∧ ¬ needed ≤ short := ⟨adequate, Nat.not_le_of_gt inadequate⟩

/-- ST Suppl. 65.3. Three limits on the property argument (reply 4). -/
theorem absence_of_one_kind_of_injustice_does_not_settle_temperance_the_scope_of_service_or_a_childs_distinct_interest
    (E : Type)
    (ownFood service futureChild : E)
    (harmsOther violatesVirtue confersSexualClaim childInterestAffected : E → Prop)
    (temperanceExample : ¬ harmsOther ownFood ∧ violatesVirtue ownFood)
    (noSexualClaim : ¬ confersSexualClaim service)
    (childConsidered : childInterestAffected futureChild)
    : ¬ (∀ x, ¬ harmsOther x → ¬ violatesVirtue x) ∧ ¬ confersSexualClaim service ∧ childInterestAffected futureChild := ⟨fun h => h ownFood temperanceExample.1 temperanceExample.2, noSexualClaim, childConsidered⟩

/-- ST Suppl. 65.3. The scope of the spouse’s claim (reply 5). -/
theorem a_purpose_limited_claim_cannot_authorize_its_holder_to_dispose_of_a_person_in_a_way_opposed_to_that_purpose
    (E : Type)
    (alienation : E)
    (compatibleWithMarriage authorizedByMaritalClaim : E → Prop)
    (injuryToGood : ¬ compatibleWithMarriage alienation)
    (scopeOfClaim : ∀ x, authorizedByMaritalClaim x → compatibleWithMarriage x)
    : ¬ authorizedByMaritalClaim alienation := fun h => injuryToGood (scopeOfClaim alienation h)

end Aquinas.Supplement
