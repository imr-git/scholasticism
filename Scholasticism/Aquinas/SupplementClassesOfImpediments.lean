import Scholasticism.Aquinas.SupplementIntentionAndMaritalGoods

namespace Aquinas.Supplement

/-- ST Suppl. 50.1. The comparison with other sacraments (objection 1). -/
theorem the_absence_of_named_impediments_elsewhere_transfers_to_marriage_only_if_the_sacraments_have_the_same_constitutive_requirements
    (E : Type)
    (marriage otherRite : E)
    (namedImpediments : E → Prop)
    (comparison : ¬ namedImpediments otherRite)
    (parity : namedImpediments marriage → namedImpediments otherRite)
    : ¬ namedImpediments marriage := fun h => comparison (parity h)

/-- ST Suppl. 50.1. Perfection and the number of possible impediments (objection 2). -/
theorem a_lower_rank_of_perfection_bounds_the_number_of_impediments_only_under_the_assumed_monotonicity_rule
    (E : Type)
    (marriage otherRite : E)
    (perfection impedimentCount : E → Nat)
    (ordering : perfection marriage ≤ perfection otherRite)
    (monotonicity : ∀ x y, perfection x ≤ perfection y → impedimentCount x ≤ impedimentCount y)
    : impedimentCount marriage ≤ impedimentCount otherRite := monotonicity marriage otherRite ordering

/-- ST Suppl. 50.1. The inference from a common wound (objection 3). -/
theorem a_universal_need_for_a_remedy_would_exclude_all_ineligible_persons_only_if_this_remedy_were_uniquely_available
    (E : Type)
    (bearsWound eligibleForMarriage : E → Prop)
    (commonWound : ∀ x, bearsWound x)
    (noAlternative : ∀ x, bearsWound x → eligibleForMarriage x)
    : ∀ x, eligibleForMarriage x := fun x => noAlternative x (commonWound x)

/-- ST Suppl. 50.1. Different rules for prohibited degrees (objection 4). -/
theorem variation_in_prohibited_degrees_eliminates_all_legal_grounds_only_on_an_exhaustive_and_rigid_account_of_law
    (E : Type)
    (degree : E)
    (varies groundedNaturally groundedPositively legitimateRule : E → Prop)
    (changing : varies degree)
    (fixedNature : ∀ x, varies x → ¬ groundedNaturally x)
    (civilExclusion : ¬ groundedPositively degree)
    (division : ∀ x, legitimateRule x → groundedNaturally x ∨ groundedPositively x)
    : ¬ legitimateRule degree := fun h => (division degree h).elim (fixedNature degree changing) civilExclusion

/-- ST Suppl. 50.1. Contradiction at a fixed case (objection 5). -/
theorem opposition_between_a_predicate_and_its_negation_at_a_fixed_case_excludes_a_middle_only_for_that_same_case
    (E : Type)
    (caseAtIssue : E)
    (allowed : E → Prop)
    (decisionAtCase : allowed caseAtIssue ∨ ¬ allowed caseAtIssue)
    : ¬ (¬ allowed caseAtIssue ∧ ¬ ¬ allowed caseAtIssue) := fun h => decisionAtCase.elim h.1 h.2

/-- ST Suppl. 50.1. Prohibition and the established bond (objection 6). -/
theorem a_prohibition_against_contracting_would_require_dissolution_only_if_every_prohibited_mode_prevented_a_true_bond
    (E : Type)
    (union : E)
    (prohibited trueBond mustDissolve : E → Prop)
    (ruleAgainst : prohibited union)
    (invalidating : ∀ x, prohibited x → ¬ trueBond x)
    (separation : ∀ x, ¬ trueBond x → mustDissolve x)
    : mustDissolve union := separation union (invalidating union ruleAgainst)

/-- ST Suppl. 50.1. Indivisibility in the definition (objection 7). -/
theorem indivisibility_excludes_dissolution_of_a_true_bond_but_does_not_by_itself_show_that_every_apparent_contract_was_true
    (E : Type)
    (caseAtIssue : E)
    (trueMarriage divisible : E → Prop)
    (premiseOfDefinition : ∀ x, trueMarriage x → ¬ divisible x)
    (apparentAsReal : trueMarriage caseAtIssue)
    : ¬ divisible caseAtIssue := premiseOfDefinition caseAtIssue apparentAsReal

/-- ST Suppl. 50.1. Dionysius on the many ways a good may fail (contrary argument 1). -/
theorem unbounded_variety_of_accidental_defects_implies_unbounded_essential_types_only_if_accidental_defects_must_all_be_essential
    (E : Type)
    (accidental essential : E → Prop)
    (manyAccidents : (E → Prop) → Prop)
    (diversity : manyAccidents accidental)
    (allegedInclusion : ∀ x, accidental x → essential x)
    (monotonicity : ∀ p q, (∀ x, p x → q x) → manyAccidents p → manyAccidents q)
    : manyAccidents essential := monotonicity accidental essential allegedInclusion diversity

/-- ST Suppl. 50.1. Particular conditions of persons (contrary argument 2). -/
theorem distinct_particular_circumstances_force_distinct_types_only_if_classification_is_injective
    (E F : Type)
    (first second : E)
    (kind : E → F)
    (differentCases : first ≠ second)
    (injectiveClassification : ∀ x y, kind x = kind y → x = y)
    : kind first ≠ kind second := fun h => differentCases (injectiveClassification first second h)

inductive HistoricalMaritalImpediment where
  | ecclesialProhibition | restrictedSeason | error | coercion | incapacityToConsummate | servileCondition | holyOrders | vow | priorMarriage | disparityOfWorship | kinship | affinity | publicHonesty | priorAdulterousCrime
  deriving DecidableEq

inductive MaritalImpedimentGround where
  | solemnity | defectOfConsent | personalCapacity | priorContinence | otherSpouse | disproportion | directKinship | relationThroughMarriage | relationThroughBetrothal | priorWrongfulRelation
  deriving DecidableEq

def groundOfMaritalImpediment : HistoricalMaritalImpediment → MaritalImpedimentGround
  | .ecclesialProhibition => .solemnity
  | .restrictedSeason => .solemnity
  | .error => .defectOfConsent
  | .coercion => .defectOfConsent
  | .incapacityToConsummate => .personalCapacity
  | .servileCondition => .personalCapacity
  | .holyOrders => .priorContinence
  | .vow => .priorContinence
  | .priorMarriage => .otherSpouse
  | .disparityOfWorship => .disproportion
  | .kinship => .directKinship
  | .affinity => .relationThroughMarriage
  | .publicHonesty => .relationThroughBetrothal
  | .priorAdulterousCrime => .priorWrongfulRelation

theorem precisely_two_of_the_fourteen_named_obstacles_are_solemnity_only_and_two_operate_through_consent (i : HistoricalMaritalImpediment) :
    (groundOfMaritalImpediment i = .solemnity ↔ i = .ecclesialProhibition ∨ i = .restrictedSeason) ∧
    (groundOfMaritalImpediment i = .defectOfConsent ↔ i = .error ∨ i = .coercion) ∧
    (groundOfMaritalImpediment i = .priorContinence ↔ i = .holyOrders ∨ i = .vow) := by
  cases i <;> decide

/-- ST Suppl. 50.1. Three reasons for a longer catalogue (reply 1). -/
theorem a_two_person_contract_has_party_specific_failure_cases_even_when_a_single_persons_conditions_are_satisfied
    (E : Type)
    (first second : E)
    (qualifiedParty : E → Prop)
    (bilateral : E → E → Prop)
    (unequal : qualifiedParty first ∧ ¬ qualifiedParty second)
    (requirement : ∀ x y, bilateral x y → qualifiedParty x ∧ qualifiedParty y)
    : qualifiedParty first ∧ ¬ bilateral first second := ⟨unequal.1, fun h => unequal.2 (requirement first second h).2⟩

/-- ST Suppl. 50.1. How many things can go wrong? (reply 2). -/
theorem an_ordering_by_number_of_prerequisites_can_go_in_the_opposite_direction_to_an_ordering_by_perfection
    (E : Type)
    (marriage comparator : E)
    (perfection requirements : E → Nat)
    (rank : perfection marriage < perfection comparator)
    (prerequisites : requirements comparator < requirements marriage)
    : ¬ (∀ x y, perfection x < perfection y → requirements x ≤ requirements y) := fun h => Nat.not_le_of_gt prerequisites (h marriage comparator rank)

/-- ST Suppl. 50.1. The premise of a unique remedy (reply 3). -/
theorem the_availability_of_another_remedy_undercuts_universal_eligibility_for_this_one
    (E F : Type)
    (person : E)
    (otherRemedy : F)
    (needsRemedy eligibleForMarriage : E → Prop)
    (adequate : F → E → Prop)
    (caseAtIssue : needsRemedy person ∧ ¬ eligibleForMarriage person)
    (alternative : adequate otherRemedy person)
    : (∃ x, needsRemedy x ∧ ¬ eligibleForMarriage x ∧ ∃ r, adequate r x) ∧ ¬ (∀ x, needsRemedy x → eligibleForMarriage x) := ⟨⟨person, caseAtIssue.1, caseAtIssue.2, ⟨otherRemedy, alternative⟩⟩, fun h => caseAtIssue.2 (h person caseAtIssue.1)⟩

/-- ST Suppl. 50.1. Which law determines which aspect? (reply 4). -/
theorem natural_divine_and_civil_law_can_each_supply_a_ground_under_an_aspect_of_the_institution
    (E : Type)
    (naturalLaw divineLaw civilLaw : E)
    (governsNature governsSacrament governsCommunity maySpecify : E → Prop)
    (aspects : governsNature naturalLaw ∧ governsSacrament divineLaw ∧ governsCommunity civilLaw)
    (authority : ∀ x, governsNature x ∨ governsSacrament x ∨ governsCommunity x → maySpecify x)
    : maySpecify naturalLaw ∧ maySpecify divineLaw ∧ maySpecify civilLaw := ⟨authority naturalLaw (Or.inl aspects.1), authority divineLaw (Or.inr (Or.inl aspects.2.1)), authority civilLaw (Or.inr (Or.inr aspects.2.2))⟩

/-- ST Suppl. 50.1. A middle between two universals (reply 5). -/
theorem eligibility_with_one_person_and_ineligibility_with_another_lie_between_the_two_universal_extremes
    (E : Type)
    (permittedPartner excludedPartner : E)
    (eligibleWith : E → Prop)
    (witnesses : eligibleWith permittedPartner ∧ ¬ eligibleWith excludedPartner)
    : ¬ (∀ p, eligibleWith p) ∧ ¬ (∀ p, ¬ eligibleWith p) := ⟨fun h => witnesses.2 (h excludedPartner), fun h => h permittedPartner witnesses.1⟩

/-- ST Suppl. 50.1. Lawfulness and validity (reply 6). -/
theorem an_omitted_required_solemnity_can_be_culpable_while_the_sacrament_stands
    (E : Type)
    (celebration : E)
    (omitsDiscipline allEssentials atFault valid : E → Prop)
    (historicalCase : omitsDiscipline celebration ∧ allEssentials celebration)
    (moralRule : ∀ x, omitsDiscipline x → atFault x)
    (constitution : ∀ x, allEssentials x → valid x)
    : atFault celebration ∧ valid celebration := ⟨moralRule celebration historicalCase.1, constitution celebration historicalCase.2⟩

/-- ST Suppl. 50.1. What the judgment dissolves (reply 7). -/
theorem a_ground_present_at_formation_and_a_later_obstacle_have_different_consequences_for_a_true_bond
    (E : Type)
    (attempted actual : E)
    (defectAtFormation laterObstacle trueBond : E → Prop)
    (formation : defectAtFormation attempted)
    (subsequent : laterObstacle actual ∧ trueBond actual)
    (essential : ∀ x, defectAtFormation x → ¬ trueBond x)
    : ¬ trueBond attempted ∧ (∃ x, laterObstacle x ∧ trueBond x) := ⟨essential attempted formation, ⟨actual, subsequent⟩⟩

/-- ST Suppl. 50.1. Defects in themselves and incidental failures (reply 8). -/
theorem a_failure_of_an_essential_condition_identifies_a_constitutive_ground_for_failure_of_the_whole
    (E F : Type)
    (attempt : E)
    (condition : F)
    (requires : F → Prop)
    (satisfied : E → F → Prop)
    (constituted : E → Prop)
    (essential : requires condition)
    (failure : ¬ satisfied attempt condition)
    (formation : ∀ x, constituted x → ∀ c, requires c → satisfied x c)
    : ¬ constituted attempt := fun h => failure (formation attempt h condition essential)

theorem arbitrarily_many_distinguishable_occurrences_can_share_a_single_general_impediment (i : HistoricalMaritalImpediment) (n m : Nat) (different : n ≠ m) :
    (i, n) ≠ (i, m) ∧ (i, n).1 = (i, m).1 :=
  ⟨fun h => different (congrArg Prod.snd h), rfl⟩

end Aquinas.Supplement
