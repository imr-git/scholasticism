import Scholasticism.Aquinas.SupplementRightsAfterContract

namespace Aquinas.Supplement

/-- ST Suppl. 53.1. To whom a promise is made (objection 1). -/
theorem greater_dignity_of_the_recipient_defeats_the_other_bond_only_if_every_priority_tracks_that_dignity
    (E : Type)
    (vow marriage : E)
    (dignity : E → Nat)
    (prevailsAgainst : E → E → Prop)
    (recipients : dignity marriage < dignity vow)
    (priority : ∀ x y, dignity x < dignity y → prevailsAgainst y x)
    : prevailsAgainst vow marriage := priority marriage vow recipients

/-- ST Suppl. 53.1. A divine command and an ecclesiastical prohibition (objection 2). -/
theorem the_kinship_rule_sets_a_precedent_for_vows_only_if_invalidation_follows_the_authority_of_the_command
    (E : Type)
    (kinship vow : E)
    (atLeastAsAuthoritative : E → E → Prop)
    (nullifies : E → Prop)
    (precedent : nullifies kinship)
    (hierarchy : atLeastAsAuthoritative vow kinship)
    (transfer : ∀ x y, atLeastAsAuthoritative x y → nullifies y → nullifies x)
    : nullifies vow := transfer vow kinship hierarchy precedent

/-- ST Suppl. 53.1. The first act and its successors (objection 3). -/
theorem a_continuing_prohibition_of_every_marital_act_would_conflict_with_the_objections_condition_for_a_valid_marriage
    (E : Type)
    (firstAct : E)
    (subsequent : E → Prop)
    (wrongful : E → Prop)
    (validUnion : Prop)
    (firstWrong : wrongful firstAct)
    (persistence : ∀ x, subsequent x → wrongful x)
    (lawfulUse : validUnion → ∃ x, (x = firstAct ∨ subsequent x) ∧ ¬ wrongful x)
    : ¬ validUnion := fun h => (lawfulUse h).elim (fun x hx => hx.2 (hx.1.elim (fun he => he.symm ▸ firstWrong) (fun hl => persistence x hl)))

/-- ST Suppl. 53.1. The objector’s appeal to marital equality (objection 4). -/
theorem an_obligation_of_reciprocity_excludes_responding_only_if_requesting_and_responding_are_subject_to_the_same_rule
    (E : Type)
    (requesting responding : E)
    (forbidden : E → Prop)
    (cannotRequest : forbidden requesting)
    (equivalence : forbidden requesting ↔ forbidden responding)
    : forbidden responding := equivalence.mp cannotRequest

/-- ST Suppl. 53.1. A distinction attributed to Clement (contrary argument 1). -/
theorem the_distinction_attributed_to_clement_qualifies_prospective_prohibition_by_recognizing_the_established_union
    (E : Type)
    (simpleVow : E)
    (forbidsContract invalidatesUnion : E → Prop)
    (authority : forbidsContract simpleVow ∧ ¬ invalidatesUnion simpleVow)
    : (∃ v, forbidsContract v ∧ ¬ invalidatesUnion v) ∧ ¬ (∀ v, forbidsContract v → invalidatesUnion v) := ⟨⟨simpleVow, authority⟩, fun h => authority.2 (h simpleVow authority.1)⟩

/-- ST Suppl. 53.1. Two orders of priority (reply 1). -/
theorem the_recipient_and_the_mode_of_obligation_can_reverse_the_priority_ranking
    (E : Type)
    (vow marriage : E)
    (dignityOfRecipient presentConveyance : E → Nat)
    (rankOfRecipient : dignityOfRecipient marriage < dignityOfRecipient vow)
    (modeOfBond : presentConveyance vow < presentConveyance marriage)
    : ¬ (∀ x y, dignityOfRecipient x < dignityOfRecipient y → presentConveyance x ≤ presentConveyance y) := fun h => (Nat.not_le_of_gt modeOfBond) (h marriage vow rankOfRecipient)

/-- ST Suppl. 53.1. Choosing the relevant cause (reply 2). -/
theorem the_vow_and_kinship_prohibitions_diverge_in_whether_the_parties_can_effect_a_transfer
    (E : Type)
    (kinship simpleVow : E)
    (forbidden canTransfer : E → Prop)
    (kinshipLaw : forbidden kinship ∧ ¬ canTransfer kinship)
    (vowLaw : forbidden simpleVow ∧ canTransfer simpleVow)
    : (∃ x, forbidden x ∧ ¬ canTransfer x) ∧ ¬ (∀ x, forbidden x → ¬ canTransfer x) := ⟨⟨kinship, kinshipLaw⟩, fun h => h simpleVow vowLaw.1 vowLaw.2⟩

/-- ST Suppl. 53.1. A new obligation after consummation (reply 3). -/
theorem the_vow_can_still_be_fulfilled_before_consummation_while_a_later_request_calls_for_performance_of_an_existing_duty
    (E : Type)
    (first laterResponse : E)
    (canStillFulfilVow owesResponse wrongful : E → Prop)
    (beforeFirst : canStillFulfilVow first)
    (firstActRule : ∀ x, canStillFulfilVow x → wrongful x)
    (incurredDuty : owesResponse laterResponse)
    (laterRule : ∀ x, owesResponse x → ¬ wrongful x)
    : wrongful first ∧ ¬ wrongful laterResponse := ⟨firstActRule first beforeFirst, laterRule laterResponse incurredDuty⟩

/-- ST Suppl. 53.1. Waiver, a spouse’s request and what remains of the vow (reply 4). -/
theorem an_outstanding_vow_can_restrict_an_unrequired_request_while_permitting_a_response_to_the_spouses_expressed_or_inferred_request
    (E : Type)
    (initiative explicitRequest inferredRequest : E)
    (responding required allowed : E → Prop)
    (initiativeStatus : ¬ responding initiative ∧ ¬ allowed initiative)
    (requests : required explicitRequest ∧ required inferredRequest)
    (duty : ∀ x, required x → responding x ∧ allowed x)
    : ¬ allowed initiative ∧ (responding explicitRequest ∧ allowed explicitRequest) ∧ (responding inferredRequest ∧ allowed inferredRequest) := ⟨initiativeStatus.2, duty explicitRequest requests.1, duty inferredRequest requests.2⟩

/-- ST Suppl. 53.2. A decretal on equal obligation before God (objection 1). -/
theorem equal_obligation_before_god_implies_equal_marital_effect_only_if_obligation_and_civil_capacity_are_measured_in_the_same_respect
    (E : Type)
    (simple solemn : E)
    (forfeitsCommunion nullifiesMarriage : E → Prop)
    (both : forfeitsCommunion simple ∧ forfeitsCommunion solemn)
    (simpleCase : ¬ nullifiesMarriage simple)
    (transfer : ∀ x y, forfeitsCommunion x → forfeitsCommunion y → ¬ nullifiesMarriage x → ¬ nullifiesMarriage y)
    : ¬ nullifiesMarriage solemn := transfer simple solemn both.1 both.2 simpleCase

/-- ST Suppl. 53.2. An oath superadded to a simple vow (objection 2). -/
theorem adding_solemnity_is_no_weaker_than_an_oath_only_under_a_single_ordering_of_obligatory_force
    (E : Type)
    (swornSimple solemn : E)
    (strength : E → Nat)
    (nullifiesMarriage : E → Prop)
    (ranking : strength solemn ≤ strength swornSimple)
    (swornCase : ¬ nullifiesMarriage swornSimple)
    (monotone : ∀ x y, strength x ≤ strength y → nullifiesMarriage x → nullifiesMarriage y)
    : ¬ nullifiesMarriage solemn := fun h => swornCase (monotone solemn swornSimple ranking h)

/-- ST Suppl. 53.2. Public scandal and a hypothetical statute (objection 3). -/
theorem shared_publicity_and_possible_legislation_explain_equal_effects_only_if_they_exhaust_the_relevant_differences
    (E : Type)
    (publicSimple solemn : E)
    (public possibleStatute nullifies : E → Prop)
    (features : public publicSimple ∧ public solemn)
    (legislative : possibleStatute publicSimple ∧ possibleStatute solemn)
    (simpleCase : ¬ nullifies publicSimple)
    (exhaustion : ∀ x y, public x → public y → possibleStatute x → possibleStatute y → ¬ nullifies x → ¬ nullifies y)
    : ¬ nullifies solemn := exhaustion publicSimple solemn features.1 features.2 legislative.1 legislative.2 simpleCase

/-- ST Suppl. 53.2. Spiritual marriage and a prior claim (contrary argument 1). -/
theorem the_prior_spiritual_marriage_supports_an_analogy_to_a_prior_exclusive_claim
    (E : Type)
    (ordinary solemn : E)
    (priorExclusive excludesAnother : E → Prop)
    (earlierBond : priorExclusive ordinary ∧ excludesAnother ordinary)
    (dedication : priorExclusive solemn)
    (commonRule : ∀ x y, priorExclusive x → excludesAnother x → priorExclusive y → excludesAnother y)
    : excludesAnother solemn := commonRule ordinary solemn earlierBond.1 earlierBond.2 dedication

/-- ST Suppl. 53.2. The authorities in the text being commented on (contrary argument 2). -/
theorem the_authorities_collected_by_lombard_distinguish_an_earlier_dedication_from_a_later_attempt_to_marry
    (E : Type)
    (profession attemptedUnion : E)
    (alreadyDedicated incompatible : E → Prop)
    (earlierThan : E → E → Prop)
    (priorPledge : alreadyDedicated profession)
    (sequence : earlierThan profession attemptedUnion)
    (argumentFromInnocent : ∀ x y, alreadyDedicated x → earlierThan x y → incompatible y)
    : incompatible attemptedUnion := argumentFromInnocent profession attemptedUnion priorPledge sequence

/-- ST Suppl. 53.2. Kind of offense, gravity and conveyance (reply 1). -/
theorem two_violations_can_belong_to_the_same_kind_of_grave_sin_while_differing_in_degree_and_in_rights_conveyed
    (E : Type)
    (simple solemn : E)
    (grave actualConveyance : E → Prop)
    (gravity : E → Nat)
    (classification : grave simple ∧ grave solemn)
    (comparison : gravity simple < gravity solemn)
    (rights : ¬ actualConveyance simple ∧ actualConveyance solemn)
    : (∃ x y, grave x ∧ grave y ∧ gravity x < gravity y) ∧ ¬ (∀ x, grave x → actualConveyance x) := ⟨⟨simple, solemn, classification.1, classification.2, comparison⟩, fun h => rights.1 (h simple classification.1)⟩

/-- ST Suppl. 53.2. Witness to an undertaking and delivery of its object (reply 2). -/
theorem the_confirmation_supplied_by_an_oath_leaves_open_the_distinct_question_of_actual_delivery
    (E : Type)
    (swornPromise solemnVow : E)
    (invokesWitness deliversObject : E → Prop)
    (sworn : invokesWitness swornPromise ∧ ¬ deliversObject swornPromise)
    (dedication : deliversObject solemnVow)
    : (∃ x, invokesWitness x ∧ ¬ deliversObject x) ∧ (∃ x, deliversObject x) := ⟨⟨swornPromise, sworn⟩, ⟨solemnVow, dedication⟩⟩

/-- ST Suppl. 53.2. The omitted feature in the proposed exhaustive account (reply 3). -/
theorem publicity_can_be_common_to_two_vows_whose_act_of_conveyance_differs
    (E : Type)
    (publicSimple solemn : E)
    (observed actualExhibition : E → Prop)
    (bothPublic : observed publicSimple ∧ observed solemn)
    (conveyed : ¬ actualExhibition publicSimple ∧ actualExhibition solemn)
    : (∃ x, observed x ∧ actualExhibition x) ∧ (∃ x, observed x ∧ ¬ actualExhibition x) := ⟨⟨solemn, bothPublic.2, conveyed.2⟩, ⟨publicSimple, bothPublic.1, conveyed.1⟩⟩

end Aquinas.Supplement
