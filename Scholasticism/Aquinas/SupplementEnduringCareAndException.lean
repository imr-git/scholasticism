import Scholasticism.Aquinas.SupplementScopeOfOrdination

namespace Aquinas.Supplement

/-- ST Suppl. 67.1. The objection from the variety of laws (objection 1). -/
theorem absence_of_uniform_public_enforcement_would_exclude_a_natural_norm_only_if_every_law_fully_enforced_it
    (E : Type)
    (norm : E)
    (everywhereEnacted naturallyDirected : E → Prop)
    (historicalPremise : ¬ everywhereEnacted norm)
    (objectorsTest : ∀ x, naturallyDirected x → everywhereEnacted x)
    : ¬ naturallyDirected norm := fun h => historicalPremise (objectorsTest norm h)

/-- ST Suppl. 67.1. The argument based on a sacramental good (objection 2). -/
theorem a_ground_in_sacramental_signification_does_not_exclude_an_independent_ground_in_the_good_of_children
    (E : Type)
    (rule : E)
    (groundedInSign groundedInCare : E → Prop)
    (dualGround : groundedInSign rule ∧ groundedInCare rule)
    : ¬ (∀ x, groundedInSign x → ¬ groundedInCare x) := fun h => h rule dualGround.1 dualGround.2

/-- ST Suppl. 67.1. The time horizon of the duty (objection 3). -/
theorem completion_of_early_instruction_is_sufficient_for_ending_the_whole_obligation_only_if_it_exhausts_the_interests_of_offspring
    (E : Type)
    (household : E)
    (instructionComplete lifelongProvisionComplete : E → Prop)
    (earlierStage : instructionComplete household)
    (laterInterests : ¬ lifelongProvisionComplete household)
    : ¬ (∀ x, instructionComplete x → lifelongProvisionComplete x) := fun h => laterInterests (h household earlierStage)

/-- ST Suppl. 67.1. Exceptional cases and a general rule (objection 4). -/
theorem a_particular_pair_that_does_not_have_children_is_not_by_itself_a_counterexample_to_a_rule_justified_for_the_common_good
    (E : Type)
    (pair : E)
    (benefitsThisPair servesCommonGood : E → Prop)
    (individualObstacle : ¬ benefitsThisPair pair)
    (generalPurpose : servesCommonGood pair)
    : ¬ (∀ x, servesCommonGood x → benefitsThisPair x) := fun h => individualObstacle (h pair generalPurpose)

/-- ST Suppl. 67.1. Matthew on human origins (contrary argument 1). -/
theorem the_appeal_to_original_institution_supplies_a_natural_norm_only_under_a_premise_linking_that_institution_to_natural_right
    (E : Type)
    (rule : E)
    (originalInstitution naturalPrescription : E → Prop)
    (matthewReading : originalInstitution rule)
    (institutionCriterion : ∀ x, originalInstitution x → naturalPrescription x)
    : naturalPrescription rule := institutionCriterion rule matthewReading

/-- ST Suppl. 67.1. The theological premise in the second contrary (contrary argument 2). -/
theorem a_general_duty_not_to_oppose_god_applies_through_the_further_premise_identifying_the_union_as_gods_act
    (E : Type)
    (separation : E)
    (undoesDivineJoining contraryToDivineAct forbiddenByNaturalLaw : E → Prop)
    (caseAtIssue : undoesDivineJoining separation)
    (interpretation : ∀ x, undoesDivineJoining x → contraryToDivineAct x)
    (lawPremise : ∀ x, contraryToDivineAct x → forbiddenByNaturalLaw x)
    : forbiddenByNaturalLaw separation := lawPremise separation (interpretation separation caseAtIssue)

/-- ST Suppl. 67.1. The limits of earlier law (reply 1). -/
theorem a_law_that_tolerates_some_departures_from_the_natural_norm_can_fail_to_enforce_a_rule_that_still_has_natural_status
    (E : Type)
    (rule : E)
    (naturallyDirected enforcedUnderEveryCode : E → Prop)
    (limitedImplementation : naturallyDirected rule ∧ ¬ enforcedUnderEveryCode rule)
    : ¬ (∀ x, naturallyDirected x → enforcedUnderEveryCode x) := fun h => limitedImplementation.2 (h rule limitedImplementation.1)

/-- ST Suppl. 67.1. One rule with two grounds (reply 2). -/
theorem direct_opposition_to_a_sign_and_consequent_opposition_to_another_good_supply_two_reasons_for_the_same_rule
    (E : Type)
    (separation : E)
    (contradictsSign frustratesProvision : E → Prop)
    (sacramentalGround : contradictsSign separation)
    (temporalGround : frustratesProvision separation)
    : (∃ x, contradictsSign x ∧ frustratesProvision x) ∧ frustratesProvision separation := ⟨⟨separation, sacramentalGround, temporalGround⟩, temporalGround⟩

/-- ST Suppl. 67.1. The cross-reference to the main answer (reply 3). -/
theorem inheritance_and_later_provision_can_extend_beyond_the_age_at_which_instruction_is_completed
    (maturity laterProvision : Nat)
    (continues : maturity < laterProvision)
    : ∃ t, maturity < t ∧ t ≤ laterProvision := ⟨laterProvision, continues, Nat.le_refl _⟩

/-- ST Suppl. 67.1. What the general law considers (reply 4). -/
theorem a_rule_assessed_by_a_common_good_need_not_maximize_every_particular_opportunity_for_generation
    (E : Type)
    (rule : E)
    (promotesCommonGood promotesEachIndividualOpportunity : E → Prop)
    (qualifiedAssessment : promotesCommonGood rule ∧ ¬ promotesEachIndividualOpportunity rule)
    : ¬ (∀ x, promotesCommonGood x → promotesEachIndividualOpportunity x) := fun h => qualifiedAssessment.2 (h rule qualifiedAssessment.1)

/-- ST Suppl. 67.2. Which good of the child is affected (objection 1). -/
theorem the_objection_to_dispensation_needs_to_show_that_the_specific_injury_falls_under_a_primary_precept
    (E : Type)
    (caseAtIssue : E)
    (injuresSomeGoodOfChild injuresPrimaryGood ordinarilyDispensable : E → Prop)
    (initialGround : injuresSomeGoodOfChild caseAtIssue)
    (assimilation : ∀ x, injuresSomeGoodOfChild x → injuresPrimaryGood x)
    (fixedRule : ∀ x, injuresPrimaryGood x → ¬ ordinarilyDispensable x)
    : ¬ ordinarilyDispensable caseAtIssue := fixedRule caseAtIssue (assimilation caseAtIssue initialGround)

/-- ST Suppl. 67.2. Two unions that both end (objection 2). -/
theorem nonpermanence_alone_does_not_show_that_a_short_temporary_arrangement_and_a_lasting_union_subsequently_ended_have_identical_duration
    (childhood brief lasting : Nat)
    (tooBrief : brief < childhood)
    (sustained : childhood ≤ lasting)
    : brief < lasting := Nat.lt_of_lt_of_le tooBrief sustained

/-- ST Suppl. 67.2. An argument from the recipient’s capacity (objection 3). -/
theorem equal_human_capacity_for_an_exception_does_not_remove_a_change_in_the_kind_of_institution_to_which_the_rule_belongs
    (E : Type)
    (earlier later : E)
    (humanCapacity : E → Nat)
    (principalSacramentalSign : E → Prop)
    (sameCapacity : humanCapacity earlier = humanCapacity later)
    (institutionalDifference : ¬ principalSacramentalSign earlier ∧ principalSacramentalSign later)
    : humanCapacity earlier = humanCapacity later ∧ earlier ≠ later := ⟨sameCapacity, fun h => institutionalDifference.1 (h ▸ institutionalDifference.2)⟩

/-- ST Suppl. 67.2. Hagar in the argument about dispensation (contrary argument 1). -/
theorem the_case_of_hagar_provides_the_contrarys_instance_only_if_the_earlier_union_is_understood_as_marital
    (E : Type)
    (hagar : E)
    (maritalRelation divinelyDirectedDeparture : E → Prop)
    (earlierReading : maritalRelation hagar)
    (genesis : divinelyDirectedDeparture hagar)
    : ∃ p, maritalRelation p ∧ divinelyDirectedDeparture p := ⟨hagar, earlierReading, genesis⟩

inductive SourceOfExceptionalPermission where | lowerCircumstances | singularDivineSign
def exceptionalScopeInArticle : NaturalPreceptAssessment → SourceOfExceptionalPermission → Bool
  | .noObstruction, _ => false
  | .derivedPrecept, _ | .primaryPrecept, .singularDivineSign => true
  | .primaryPrecept, .lowerCircumstances => false
theorem ordinary_exceptions_to_derived_rules_and_the_sources_claim_of_a_singular_divine_sign_have_different_scopes
    (precept : NaturalPreceptAssessment) :
    (exceptionalScopeInArticle precept .lowerCircumstances = true ↔ precept = .derivedPrecept) ∧
    (exceptionalScopeInArticle precept .singularDivineSign = true ↔ precept ≠ .noObstruction) := by
  cases precept <;> simp [exceptionalScopeInArticle]

/-- ST Suppl. 67.2. The primary period and later provision (reply 1). -/
theorem the_primary_work_of_childhood_care_and_a_later_transfer_of_inheritance_can_have_distinct_ends_in_time
    (maturity inheritance : Nat)
    (laterTransfer : maturity < inheritance)
    : ¬ inheritance ≤ maturity := Nat.not_le_of_gt laterTransfer

theorem a_reference_to_the_exceptional_command_in_hosea_does_not_supply_an_ordinary_exception_to_a_primary_precept :
    exceptionalScopeInArticle .primaryPrecept .lowerCircumstances = false ∧
      exceptionalScopeInArticle .primaryPrecept .singularDivineSign = true := ⟨rfl, rfl⟩

/-- ST Suppl. 67.2. The sacramental institution remains in force (reply 3). -/
theorem indissolubility_can_belong_to_different_levels_under_a_natural_end_and_under_the_churchs_revealed_sacramental_sign
    (E : Type)
    (union : E)
    (secondaryNaturalGround primarySignGround : E → Prop)
    (naturalAspect : secondaryNaturalGround union)
    (sacramentalAspect : primarySignGround union)
    : ∃ x, secondaryNaturalGround x ∧ primarySignGround x := ⟨union, naturalAspect, sacramentalAspect⟩

end Aquinas.Supplement
