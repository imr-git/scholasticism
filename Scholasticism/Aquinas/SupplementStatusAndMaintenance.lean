import Scholasticism.Aquinas.SupplementProcedureAndPublicRecord

namespace Aquinas.Supplement

/-- ST Suppl. 68.1. Which sense of nature supplies the premise? (objection 1). -/
theorem a_birth_according_to_biological_nature_does_not_entail_inclusion_in_a_specific_medieval_legal_class
    (E : Type)
    (child : E)
    (biologicalBirth historicalLegalClass : E → Prop)
    (countercase : biologicalBirth child ∧ ¬ historicalLegalClass child)
    : ¬ (∀ p, biologicalBirth p → historicalLegalClass p) := fun h => countercase.2 (h child countercase.1)

/-- ST Suppl. 68.1. Public reputation and private knowledge (objection 2). -/
theorem ignorance_by_a_public_tribunal_does_not_entail_ignorance_by_the_people_entering_the_union
    (E : Type)
    (impediment : E)
    (knownToSpouses knownToChurch : E → Prop)
    (informationGap : knownToSpouses impediment ∧ ¬ knownToChurch impediment)
    : ¬ (∀ p, ¬ knownToChurch p → ¬ knownToSpouses p) := fun h => h impediment informationGap.2 informationGap.1

/-- ST Suppl. 68.1. The contrary’s naming argument (contrary argument 1). -/
theorem the_contrary_extracts_an_instance_of_the_medieval_legal_category_from_its_rule_and_a_birth_the_rule_covers
    (E : Type)
    (child : E)
    (outsideTheLegalRule classified : E → Prop)
    (caseApplies : outsideTheLegalRule child)
    (naming : ∀ p, outsideTheLegalRule p → classified p)
    : ∃ p, classified p := ⟨child, naming child caseApplies⟩

inductive MedievalFiliation where | lawfulBirth | simpleFornication | adoption | excludedUnion
def filiationPredicates : MedievalFiliation → Bool × Bool
  | .lawfulBirth => (true, true)
  | .simpleFornication => (true, false)
  | .adoption => (false, true)
  | .excludedUnion => (false, false)
theorem the_four_historical_classes_realize_every_pair_of_the_sources_natural_and_legal_predicates
    (natural legal : Bool) : ∃ c, filiationPredicates c = (natural, legal) := by
  cases natural <;> cases legal
  · exact ⟨.excludedUnion, rfl⟩
  · exact ⟨.adoption, rfl⟩
  · exact ⟨.simpleFornication, rfl⟩
  · exact ⟨.lawfulBirth, rfl⟩

/-- ST Suppl. 68.1. The two uses of nature (reply 1). -/
theorem the_sources_moral_assessment_of_the_parents_act_does_not_deny_that_the_act_exercises_a_generative_power
    (E : Type)
    (act : E)
    (generative normativelyOrdered : E → Prop)
    (distinction : generative act ∧ ¬ normativelyOrdered act)
    : ¬ (∀ x, generative x → normativelyOrdered x) := fun h => distinction.2 (h act distinction.1)

/-- ST Suppl. 68.1. Good faith and a hidden impediment (reply 2). -/
theorem the_putative_union_exception_distinguishes_good_faith_public_celebration_from_known_or_affected_ignorance
    (E : Type)
    (publicGoodFaith publicWithKnowledge secretAffected : E)
    (excuses : E → Prop)
    (accepted : excuses publicGoodFaith)
    (excluded : ¬ excuses publicWithKnowledge ∧ ¬ excuses secretAffected)
    : publicGoodFaith ≠ publicWithKnowledge ∧ publicGoodFaith ≠ secretAffected := ⟨fun h => excluded.1 (h ▸ accepted), fun h => excluded.2 (h ▸ accepted)⟩

/-- ST Suppl. 68.2. Ezekiel 18 and the subject of punishment (objection 1). -/
theorem the_childs_lack_of_personal_fault_excludes_a_penalty_if_personal_fault_is_necessary_for_punishment
    (E : Type)
    (child : E)
    (personallyAtFault punished : E → Prop)
    (ezekielReading : ∀ p, punished p → personallyAtFault p)
    (ownConduct : ¬ personallyAtFault child)
    : ¬ punished child := fun h => ownConduct (ezekielReading child h)

/-- ST Suppl. 68.2. The proposed analogy with divine justice (objection 2). -/
theorem transferring_equal_natural_gifts_to_equal_legal_incidents_requires_an_additional_rule_between_the_two_orders
    (E : Type)
    (one other : E)
    (naturalGifts legalIncidents : E → Nat)
    (common : naturalGifts one = naturalGifts other)
    (difference : legalIncidents one ≠ legalIncidents other)
    : ¬ (∀ x y, naturalGifts x = naturalGifts y → legalIncidents x = legalIncidents y) := fun h => difference (h one other common)

/-- ST Suppl. 68.2. Abraham’s gifts and Isaac’s inheritance (contrary argument 1). -/
theorem the_genesis_example_distinguishes_receiving_a_gift_from_succeeding_to_the_fathers_estate
    (E : Type)
    (son : E)
    (receivedGift succeeded : E → Prop)
    (narrative : receivedGift son ∧ ¬ succeeded son)
    : ¬ (∀ p, receivedGift p → succeeded p) := fun h => narrative.2 (h son narrative.1)

def restrictedSixths : MedievalFiliation → Option Nat
  | .simpleFornication => some 1
  | .excludedUnion => some 0
  | _ => none
theorem a_zero_statutory_inheritance_and_a_one_sixth_cap_can_both_coexist_with_a_duty_to_supply_necessities
    (parentsOweNecessities : MedievalFiliation → Prop)
    (maintenance : ∀ c, parentsOweNecessities c) :
    (restrictedSixths .simpleFornication = some 1 ∧ parentsOweNecessities .simpleFornication) ∧
    (restrictedSixths .excludedUnion = some 0 ∧ parentsOweNecessities .excludedUnion) :=
  ⟨⟨rfl, maintenance _⟩, ⟨rfl, maintenance _⟩⟩

/-- ST Suppl. 68.2. The analogy of royal succession (reply 1). -/
theorem a_possible_claim_to_a_crown_in_another_circumstance_does_not_establish_the_deprivation_of_an_existing_right
    (E : Type)
    (crown : E)
    (potentiallyOwed presentlyOwed : E → Prop)
    (birthCondition : potentiallyOwed crown ∧ ¬ presentlyOwed crown)
    : ¬ (∀ x, potentiallyOwed x → presentlyOwed x) := fun h => birthCondition.2 (h crown birthCondition.1)

/-- ST Suppl. 68.2. Goods assigned through human will (reply 2). -/
theorem different_civil_entitlements_do_not_force_a_difference_in_the_natural_goods_of_generation
    (E : Type)
    (one other : E)
    (naturalGoods civilPosition : E → Nat)
    (sameOriginGoods : naturalGoods one = naturalGoods other)
    (differentLaw : civilPosition one ≠ civilPosition other)
    : ¬ (∀ x y, civilPosition x ≠ civilPosition y → naturalGoods x ≠ naturalGoods y) := fun h => h one other differentLaw sameOriginGoods

/-- ST Suppl. 68.3. Difference of status and direction of a grant (objection 1). -/
theorem symmetry_of_inequality_between_classes_does_not_make_an_authorized_change_of_status_reversible
    (E : Type)
    (earlier later : E)
    (authorized : E → E → Prop)
    (forward : authorized earlier later)
    (reverseDenied : ¬ authorized later earlier)
    : earlier ≠ later ∧ ¬ (∀ x y, authorized x y → authorized y x) := ⟨by intro h; cases h; exact reverseDenied forward, fun h => reverseDenied (h earlier later forward)⟩

/-- ST Suppl. 68.3. The unchangeability of a past act (objection 2). -/
theorem a_past_event_can_remain_fixed_while_the_civil_consequences_for_a_child_change
    (E : Type)
    (before after : E)
    (historicalOrigin civilIncident : E → Nat)
    (history : historicalOrigin before = historicalOrigin after)
    (change : civilIncident before ≠ civilIncident after)
    : ¬ (∀ x y, historicalOrigin x = historicalOrigin y → civilIncident x = civilIncident y) := fun h => change (h before after history)

/-- ST Suppl. 68.3. The competence of the lawgiver (contrary argument 1). -/
theorem a_legislative_power_to_revoke_a_legal_incident_applies_to_the_incident_imposed_by_positive_law
    (E : Type)
    (disability : E)
    (imposedByStatute mayRescind : E → Prop)
    (positiveLaw : imposedByStatute disability)
    (competence : ∀ rule, imposedByStatute rule → mayRescind rule)
    : mayRescind disability := competence disability positiveLaw

inductive RouteToLegitimation where
  | laterMarriage | papalDispensation | imperialCourtService | imperialPresentationOfWill
  | petitionWhenNoOtherHeir | publicAcknowledgment
structure RecognitionEvidence where
  laterMarriage : Prop
  noAdultery : Prop
  papalGrant : Prop
  offeredToCourt : Prop
  namedInWill : Prop
  presentedWill : Prop
  noOtherLawfulChild : Prop
  petitionedPrince : Prop
  publicOrThreeSignatures : Prop
  namedWithoutQualification : Prop
def recognitionEnabled (e : RecognitionEvidence) : RouteToLegitimation → Prop
  | .laterMarriage => e.laterMarriage ∧ e.noAdultery
  | .papalDispensation => e.papalGrant
  | .imperialCourtService => e.offeredToCourt
  | .imperialPresentationOfWill => e.namedInWill ∧ e.presentedWill
  | .petitionWhenNoOtherHeir => e.noOtherLawfulChild ∧ e.petitionedPrince
  | .publicAcknowledgment => e.publicOrThreeSignatures ∧ e.namedWithoutQualification
theorem the_testamentary_route_requires_both_nomination_and_presentation_while_later_marriage_has_its_own_exception
    (e : RecognitionEvidence) (noPresentation : ¬ e.presentedWill)
    (exceptionApplies : ¬ e.noAdultery) (granted : e.papalGrant) :
    ¬ recognitionEnabled e .imperialPresentationOfWill ∧
    ¬ recognitionEnabled e .laterMarriage ∧ recognitionEnabled e .papalDispensation := by
  exact ⟨fun h => noPresentation h.2, fun h => exceptionApplies h.2, granted⟩

/-- ST Suppl. 68.3. Granting a benefit and imposing a loss (reply 1). -/
theorem loss_of_an_inheritance_for_later_fault_does_not_reclassify_the_original_birth
    (E : Type)
    (heir : E)
    (lostInheritance lawfulBirth : E → Prop)
    (exampleGiven : lostInheritance heir ∧ lawfulBirth heir)
    : ¬ (∀ p, lostInheritance p → ¬ lawfulBirth p) := fun h => h heir exampleGiven.1 exampleGiven.2

/-- ST Suppl. 68.3. The bearer of the defect (reply 2). -/
theorem a_moral_defect_of_the_parents_act_cannot_be_inferred_to_be_an_intrinsic_defect_of_the_child
    (E : Type)
    (act child : E)
    (bearsDefect : E → Prop)
    (distinctSubjects : bearsDefect act ∧ ¬ bearsDefect child)
    : act ≠ child := fun h => distinctSubjects.2 (h ▸ distinctSubjects.1)

end Aquinas.Supplement
