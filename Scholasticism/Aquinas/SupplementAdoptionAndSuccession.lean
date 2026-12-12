import Scholasticism.Aquinas.SupplementSponsorsAndFamilies

namespace Aquinas.Supplement

/-- ST Suppl. 57.1. Must every adoption transfer household power? (objection 1). -/
theorem a_case_without_transfer_of_household_power_refutes_a_definition_that_requires_that_transfer_in_every_adoption
    (E : Type)
    (adopter : E)
    (adoption transfersPower : E → Prop)
    (counterexample : adoption adopter ∧ ¬ transfersPower adopter)
    : ¬ (∀ x, adoption x → transfersPower x) := fun h => counterexample.2 (h adopter counterexample.1)

/-- ST Suppl. 57.1. Parents lay up for children in 2 Corinthians 12 (objection 2). -/
theorem the_absence_of_inheritance_in_one_adoption_requires_a_restricted_understanding_of_the_parental_duty_to_provide
    (E : Type)
    (caseAtIssue : E)
    (adopted succeeds : E → Prop)
    (caseOfNoSuccession : adopted caseAtIssue ∧ ¬ succeeds caseAtIssue)
    : ¬ (∀ x, adopted x → succeeds x) := fun h => caseOfNoSuccession.2 (h caseAtIssue caseOfNoSuccession.1)

/-- ST Suppl. 57.1. Biological capacity and legal competence (objection 3). -/
theorem an_asymmetry_between_generative_capacity_and_legal_power_precludes_identifying_their_conditions
    (E : Type)
    (person : E)
    (canGenerate mayAdopt : E → Prop)
    (exampleCase : canGenerate person ∧ ¬ mayAdopt person)
    : ¬ (∀ x, canGenerate x → mayAdopt x) := fun h => exampleCase.2 (h person exampleCase.1)

/-- ST Suppl. 57.1. A proposed inference from childlessness (objection 4). -/
theorem a_proposed_preference_for_those_wholly_unable_to_generate_conflicts_with_the_restriction_recorded_in_the_historical_rule
    (E : Type)
    (person : E)
    (unableToGenerate mayAdopt : E → Prop)
    (permanentIncapacity : unableToGenerate person)
    (deniedUnderRule : ¬ mayAdopt person)
    : ¬ (∀ x, unableToGenerate x → mayAdopt x) := fun h => deniedUnderRule (h person permanentIncapacity)

/-- ST Suppl. 57.1. A younger person and an older one (objection 5). -/
theorem the_baptismal_age_example_reaches_adoption_only_if_the_two_institutions_have_identical_age_constraints
    (E : Type)
    (young older : E)
    (canBaptize canAdopt : E → E → Prop)
    (spiritualCase : canBaptize young older)
    (civilLimit : ¬ canAdopt young older)
    : ¬ (∀ x y, canBaptize x y → canAdopt x y) := fun h => civilLimit (h young older spiritualCase)

/-- ST Suppl. 57.1. Which generation does the new relationship occupy? (objection 6). -/
theorem equating_all_adoptive_placements_with_the_first_generation_would_exclude_the_grandchild_position_in_the_definition
    (E : Type)
    (person : E)
    (placedAsChild placedAsGrandchild : E → Prop)
    (onlyImmediate : placedAsChild person)
    (exclusivity : ∀ x, placedAsChild x → ¬ placedAsGrandchild x)
    : ¬ placedAsGrandchild person := exclusivity person onlyImmediate

/-- ST Suppl. 57.1. Charity and an outsider to the succession (objection 7). -/
theorem charity_for_a_relative_would_determine_eligibility_for_adoption_only_if_legal_succession_followed_the_same_order_as_affection
    (E : Type)
    (relative outsider : E)
    (affection : E → Nat)
    (preferredForAdoption : E → E → Prop)
    (priority : affection outsider < affection relative)
    (transfer : ∀ x y, affection x < affection y → preferredForAdoption y x)
    : preferredForAdoption relative outsider := transfer outsider relative priority

inductive HistoricalFormOfAdoption where | adrogation | simpleAdoption
inductive AuthorizingOffice where | prince | magistrate
structure ReportedAdoptionEffects where
  office : AuthorizingOffice
  adopteeMustBeIndependent : Bool
  transfersHouseholdPower : Bool
  succeedsIntestate : Bool
  protectedQuarter : Bool
def legalEffectsInText : HistoricalFormOfAdoption → ReportedAdoptionEffects
  | .adrogation => ⟨.prince, true, true, true, true⟩
  | .simpleAdoption => ⟨.magistrate, false, false, false, false⟩
theorem adrogation_and_simple_adoption_have_different_authorizations_powers_and_inheritance_consequences_in_the_source :
    legalEffectsInText .adrogation = ⟨.prince, true, true, true, true⟩ ∧
    legalEffectsInText .simpleAdoption = ⟨.magistrate, false, false, false, false⟩ ∧
    (legalEffectsInText .adrogation).office ≠ (legalEffectsInText .simpleAdoption).office :=
  ⟨rfl, rfl, fun h => by cases h⟩

/-- ST Suppl. 57.1. Ordinary civil capacity and an exception (reply 3). -/
theorem a_special_princely_concession_is_the_only_recourse_under_the_stated_rule_when_ordinary_dispositive_capacity_is_absent
    (E : Type)
    (person : E)
    (ordinaryCapacity grantedException mayAdopt : E → Prop)
    (lack : ¬ ordinaryCapacity person)
    (rule : ∀ x, mayAdopt x → ordinaryCapacity x ∨ grantedException x)
    : mayAdopt person → grantedException person := fun h => (rule person h).elim (fun hcap => False.elim (lack hcap)) id

/-- ST Suppl. 57.1. Prior claims in the succession and a claim about consolation (reply 4). -/
theorem rights_attributed_to_other_heirs_can_supply_a_separate_ground_for_the_historical_restriction
    (E : Type)
    (estate : E)
    (reservedToKin freelyAssignable : E → Prop)
    (otherHeirs : reservedToKin estate)
    (exclusive : ∀ x, reservedToKin x → ¬ freelyAssignable x)
    : ¬ freelyAssignable estate := exclusive estate otherHeirs

/-- ST Suppl. 57.1. Different age conditions for baptismal and legal parenthood (reply 5). -/
theorem requiring_a_positive_age_gap_for_legal_adoption_rules_out_a_younger_adopter_despite_the_baptismal_example
    (adopter adoptee gap : Nat)
    (requiredGap : 0 < gap)
    (adoptionCondition : adoptee + gap ≤ adopter)
    : adoptee < adopter := by omega

/-- ST Suppl. 57.1. Replacement in a later generation (reply 6). -/
theorem a_successor_can_be_placed_in_a_grandchilds_vacancy_when_the_legal_replacement_preserves_the_vacant_generation
    (E : Type)
    (lost replacement : E)
    (generation : E → Nat)
    (vacancy : generation lost = 2)
    (placement : generation replacement = generation lost)
    : generation replacement = 2 := placement.trans vacancy

/-- ST Suppl. 57.1. An outsider to which relationship? (reply 7). -/
theorem kinship_in_blood_and_being_outside_the_succession_can_coexist_in_one_eligible_candidate
    (E : Type)
    (relative : E)
    (bloodRelative hasIndependentSuccessionRight : E → Prop)
    (status : bloodRelative relative ∧ ¬ hasIndependentSuccessionRight relative)
    : (∃ x, bloodRelative x ∧ ¬ hasIndependentSuccessionRight x) ∧ ¬ (∀ x, bloodRelative x → hasIndependentSuccessionRight x) := ⟨⟨relative, status⟩, fun h => status.2 (h relative status.1)⟩

/-- ST Suppl. 57.2. A cleric’s pastoral care of the parish (objection 1). -/
theorem a_parish_priests_spiritual_care_does_not_make_every_parishioner_an_affine_of_his_family
    (E : Type)
    (parishioner : E)
    (underPastoralCare legallyRelated : E → Prop)
    (caseAtIssue : underPastoralCare parishioner ∧ ¬ legallyRelated parishioner)
    : ¬ (∀ x, underPastoralCare x → legallyRelated x) := fun h => caseAtIssue.2 (h parishioner caseAtIssue.1)

/-- ST Suppl. 57.2. A benefit and a reconstituted household (objection 2). -/
theorem a_benefit_alone_does_not_create_a_household_relation_and_so_cannot_explain_adoption_if_it_were_nothing_more
    (E : Type)
    (act : E)
    (onlyBenefaction createsLegalTie : E → Prop)
    (allegation : onlyBenefaction act)
    (rule : ∀ x, onlyBenefaction x → ¬ createsLegalTie x)
    : ¬ createsLegalTie act := rule act allegation

/-- ST Suppl. 57.2. Nourishment, teaching and a place in the family (objection 3). -/
theorem a_teacher_or_nurse_can_supply_parental_services_without_incurring_the_legal_relation_for_adoption
    (E : Type)
    (teacher nurse : E)
    (suppliesService legallyRelated : E → Prop)
    (teacherCase : suppliesService teacher ∧ ¬ legallyRelated teacher)
    (nurseCase : suppliesService nurse ∧ ¬ legallyRelated nurse)
    : ¬ (∀ x, suppliesService x → legallyRelated x) ∧ suppliesService nurse := ⟨fun h => teacherCase.2 (h teacher teacherCase.1), nurseCase.1⟩

/-- ST Suppl. 57.2. The authority competent to regulate a sacrament (objection 4). -/
theorem civil_origin_rules_out_a_sacramental_consequence_only_if_the_church_never_adopts_the_same_prohibition
    (E : Type)
    (rule : E)
    (civil affectsMarriage : E → Prop)
    (civilOrigin : civil rule)
    (jurisdictionalExclusion : ∀ x, civil x → ¬ affectsMarriage x)
    : ¬ affectsMarriage rule := jurisdictionalExclusion rule civilOrigin

/-- ST Suppl. 57.2. Legally instituted kinship (contrary argument 1). -/
theorem the_definition_of_legal_kinship_combines_with_the_impediment_principle_to_give_a_bar_in_the_eligible_cases
    (E : Type)
    (pair : E)
    (linkedByAdoption legalKin barred : E → Prop)
    (adoption : linkedByAdoption pair)
    (definition : ∀ x, linkedByAdoption x → legalKin x)
    (historicalRule : ∀ x, legalKin x → barred x)
    : barred pair := historicalRule pair (definition pair adoption)

/-- ST Suppl. 57.2. The actual authority in Lombard IV.42 (contrary argument 2). -/
theorem the_reported_authority_names_an_adoptive_child_and_natural_child_as_a_prohibited_pair
    (E : Type)
    (child sibling : E)
    (siblingInAdoptiveHouse mayMarry : E → E → Prop)
    (relation : siblingInAdoptiveHouse child sibling)
    (historicalCanon : ∀ x y, siblingInAdoptiveHouse x y → ¬ mayMarry x y)
    : ¬ mayMarry child sibling := historicalCanon child sibling relation

/-- ST Suppl. 57.2. One reply to the first three objections (reply 1). -/
theorem ordinary_services_that_do_not_create_the_required_household_exposure_fail_to_generate_its_specific_impediment
    (E : Type)
    (spiritualCare benefaction instruction : E)
    (sharedHousehold givesSpecificBar : E → Prop)
    (cases : ¬ sharedHousehold spiritualCare ∧ ¬ sharedHousehold benefaction ∧ ¬ sharedHousehold instruction)
    (required : ∀ x, givesSpecificBar x → sharedHousehold x)
    : ¬ givesSpecificBar spiritualCare ∧ ¬ givesSpecificBar benefaction ∧ ¬ givesSpecificBar instruction := ⟨fun h => cases.1 (required spiritualCare h), fun h => cases.2.1 (required benefaction h), fun h => cases.2.2 (required instruction h)⟩

/-- ST Suppl. 57.2. Civil enactment and ecclesiastical adoption (reply 2). -/
theorem a_civil_prohibition_without_ecclesiastical_approval_is_insufficient_on_the_authors_account_of_a_marital_impediment
    (E : Type)
    (prohibition : E)
    (civil approvedByChurch bindingInMarriage : E → Prop)
    (civilSource : civil prohibition)
    (approvalAbsent : ¬ approvedByChurch prohibition)
    (requirement : ∀ x, bindingInMarriage x → approvedByChurch x)
    : civil prohibition ∧ ¬ bindingInMarriage prohibition := ⟨civilSource, fun h => approvalAbsent (requirement prohibition h)⟩

end Aquinas.Supplement
