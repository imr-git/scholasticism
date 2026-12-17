import Scholasticism.Aquinas.SupplementAttributedCausesAndIntervals

namespace Aquinas.Supplement

/-- ST Suppl. 58.4. Protecting the innocent spouse (objection 1). -/
theorem a_rule_protecting_the_innocent_spouse_excludes_dissolution_as_a_penalty_on_the_stated_assumption_of_injury
    (E : Type)
    (marriage : E)
    (dissolutionInjuresInnocent dissolveAsPenalty : E → Prop)
    (injury : dissolutionInjuresInnocent marriage)
    (rule : ∀ x, dissolutionInjuresInnocent x → ¬ dissolveAsPenalty x)
    : ¬ dissolveAsPenalty marriage := rule marriage injury

/-- ST Suppl. 58.4. Comparative gravity and the family relation (objection 2). -/
theorem the_other_offenses_greater_gravity_determines_the_effect_only_if_impediments_track_gravity
    (E : Type)
    (spouseRelative ownRelative : E)
    (gravity : E → Nat)
    (impedes : E → Prop)
    (ranking : gravity spouseRelative < gravity ownRelative)
    (graverCase : ¬ impedes ownRelative)
    (monotone : ∀ x y, gravity x < gravity y → impedes x → impedes y)
    : ¬ impedes spouseRelative := fun h => graverCase (monotone spouseRelative ownRelative ranking h)

/-- ST Suppl. 58.4. A later marriage after the wife’s death (objection 3). -/
theorem the_later_marriages_survival_excludes_automatic_dissolution_under_a_penal_prohibition
    (E : Type)
    (laterUnion : E)
    (subjectToPenalty valid : E → Prop)
    (caseAtIssue : subjectToPenalty laterUnion ∧ valid laterUnion)
    : ¬ (∀ x, subjectToPenalty x → ¬ valid x) := fun h => h laterUnion caseAtIssue.1 caseAtIssue.2

/-- ST Suppl. 58.4. A case already covered by affinity (objection 4). -/
theorem the_absence_of_an_independent_name_in_the_mnemonic_is_decisive_only_if_no_impediment_can_be_included_under_another_head
    (E : Type)
    (ground : E)
    (separatelyListed canInvalidate : E → Prop)
    (omission : ¬ separatelyListed ground)
    (requirement : ∀ x, canInvalidate x → separatelyListed x)
    : ¬ canInvalidate ground := fun h => omission (requirement ground h)

/-- ST Suppl. 58.4. When the kinship arose (contrary argument 1). -/
theorem the_affinity_argument_dissolves_an_apparent_union_when_the_link_precedes_the_marriage_under_review
    (E : Type)
    (pair : E)
    (earlierAffinity validLaterUnion : E → Prop)
    (antecedent : earlierAffinity pair)
    (diriment : ∀ x, earlierAffinity x → ¬ validLaterUnion x)
    : ¬ validLaterUnion pair := diriment pair antecedent

/-- ST Suppl. 58.4. An argument about matching a penalty to its object (contrary argument 2). -/
theorem the_penal_analogy_requires_a_rule_selecting_loss_of_marriage_as_the_proportionate_consequence
    (E : Type)
    (offender : E)
    (offendedAgainstMarriage shouldLoseMarriage : E → Prop)
    (offense : offendedAgainstMarriage offender)
    (penalReading : ∀ x, offendedAgainstMarriage x → shouldLoseMarriage x)
    : shouldLoseMarriage offender := penalReading offender offense

inductive AffinityTimingCase where
  | beforeWedding | duringConsummatedMarriage | afterDeathUnderPenalty (dispensed : Bool)
inductive EffectOfAffinityTiming where
  | antecedentObstacle | priorRightsPreserved | validButForbidden | permittedAfterDispensation
def assessedAffinityTiming : AffinityTimingCase → EffectOfAffinityTiming
  | .beforeWedding => .antecedentObstacle
  | .duringConsummatedMarriage => .priorRightsPreserved
  | .afterDeathUnderPenalty false => .validButForbidden
  | .afterDeathUnderPenalty true => .permittedAfterDispensation
theorem a_prior_affinal_obstacle_a_later_violation_and_a_widowers_penal_restriction_have_different_effects :
    assessedAffinityTiming .beforeWedding = .antecedentObstacle ∧
    assessedAffinityTiming .duringConsummatedMarriage = .priorRightsPreserved ∧
    assessedAffinityTiming (.afterDeathUnderPenalty false) = .validButForbidden ∧
    assessedAffinityTiming (.afterDeathUnderPenalty true) = .permittedAfterDispensation := ⟨rfl, rfl, rfl, rfl⟩

/-- ST Suppl. 58.5. The historical age of a guardian’s oversight (objection 1). -/
theorem eligibility_for_one_contract_before_twenty_five_refutes_identifying_it_with_full_independent_disposal_of_property
    (E : Type)
    (person : E)
    (mayMarry mayManageWithoutGuardian : E → Prop)
    (counterexample : mayMarry person ∧ ¬ mayManageWithoutGuardian person)
    : ¬ (∀ x, mayMarry x → mayManageWithoutGuardian x) := fun h => counterexample.2 (h person counterexample.1)

/-- ST Suppl. 58.5. Perpetual bonds with different conditions (objection 2). -/
theorem the_age_rule_for_religious_profession_transfers_only_if_the_legal_thresholds_of_all_permanent_bonds_agree
    (E : Type)
    (profession marriage : E)
    (perpetual : E → Prop)
    (threshold : E → Nat)
    (both : perpetual profession ∧ perpetual marriage)
    (newConstitution : threshold profession = 14)
    (uniformity : ∀ x y, perpetual x → perpetual y → threshold x = threshold y)
    : threshold marriage = 14 := (uniformity marriage profession both.2 both.1).trans newConstitution

/-- ST Suppl. 58.5. A common requirement and two legal presumptions (objection 3). -/
theorem shared_need_for_consent_yields_equal_age_rules_only_if_the_historical_law_uses_a_single_presumption_for_both_groups
    (E : Type)
    (first second : E)
    (requiresConsent : E → Prop)
    (threshold : E → Nat)
    (both : requiresConsent first ∧ requiresConsent second)
    (oneThreshold : ∀ x y, requiresConsent x → requiresConsent y → threshold x = threshold y)
    : threshold first = threshold second := oneThreshold first second both.1 both.2

/-- ST Suppl. 58.5. A temporary condition and a present inability to consent (objection 4). -/
theorem knowledge_that_age_is_a_temporary_condition_would_remove_the_bar_only_if_the_only_ground_were_permanent_bodily_incapacity
    (E : Type)
    (person : E)
    (permanentBodilyImpairment currentlyBarred : E → Prop)
    (temporary : ¬ permanentBodilyImpairment person)
    (soleGround : ∀ x, currentlyBarred x → permanentBodilyImpairment x)
    : ¬ currentlyBarred person := fun h => temporary (soleGround person h)

/-- ST Suppl. 58.5. A second reference to the mnemonic (objection 5). -/
theorem a_legal_age_ground_can_be_omitted_by_name_only_if_the_previous_list_allows_no_implicit_members
    (E : Type)
    (ageCondition : E)
    (expresslyNamed impedes : E → Prop)
    (absence : ¬ expresslyNamed ageCondition)
    (presumedExhaustion : ∀ x, impedes x → expresslyNamed x)
    : ¬ impedes ageCondition := fun h => absence (presumedExhaustion ageCondition h)

/-- ST Suppl. 58.5. The qualification that a rule holds for the most part (contrary argument 1). -/
theorem a_rule_applied_to_the_usual_case_of_an_age_group_does_not_show_that_every_individual_in_it_has_the_same_capacity
    (E : Type)
    (representative : E)
    (lacksRelevantCapacity fitsContract : E → Prop)
    (typicalCase : lacksRelevantCapacity representative)
    (decretal : ∀ x, lacksRelevantCapacity x → ¬ fitsContract x)
    : ¬ fitsContract representative := decretal representative typicalCase

/-- ST Suppl. 58.5. A proposed limit from natural growth (contrary argument 2). -/
theorem the_appeal_to_limits_of_natural_growth_supports_a_statutory_age_only_with_an_analogy_between_development_and_legal_capacity
    (E : Type)
    (development marriage : E)
    (hasDeterminateThreshold : E → Prop)
    (growth : hasDeterminateThreshold development)
    (analogy : hasDeterminateThreshold development → hasDeterminateThreshold marriage)
    : hasDeterminateThreshold marriage := analogy growth

/-- ST Suppl. 58.5. Different demands of deliberation (reply 1). -/
theorem capacity_for_one_type_of_deliberation_need_not_imply_independent_competence_for_all_economic_contracts
    (E : Type)
    (person : E)
    (mayGiveMaritalConsent mayManageEstate : E → Prop)
    (historicalComparison : mayGiveMaritalConsent person ∧ ¬ mayManageEstate person)
    : (∃ x, mayGiveMaritalConsent x ∧ ¬ mayManageEstate x) ∧ ¬ (∀ x, mayGiveMaritalConsent x → mayManageEstate x) := ⟨⟨person, historicalComparison⟩, fun h => historicalComparison.2 (h person historicalComparison.1)⟩

/-- ST Suppl. 58.5. Religious profession as a distinct undertaking (reply 2). -/
theorem the_same_length_of_two_commitments_does_not_make_their_deliberative_difficulty_equal
    (E : Type)
    (marriage profession : E)
    (perpetual : E → Prop)
    (difficulty : E → Nat)
    (both : perpetual marriage ∧ perpetual profession)
    (ranking : difficulty marriage < difficulty profession)
    : ¬ (∀ x y, perpetual x → perpetual y → difficulty x = difficulty y) := fun h => (Nat.ne_of_lt ranking) (h marriage profession both.1 both.2)

/-- ST Suppl. 58.5. The stated numbers in the historical rule (reply 3). -/
theorem the_sources_two_ordinarily_assigned_thresholds_differ_numerically_while_consent_remains_common
    (firstThreshold secondThreshold : Nat)
    (historicalValues : firstThreshold = 12 ∧ secondThreshold = 14)
    : firstThreshold < secondThreshold := by omega

/-- ST Suppl. 58.5. The distinct ground in consent (reply 4). -/
theorem absence_of_present_capacity_for_reasoned_consent_is_sufficient_to_block_formation_even_if_the_condition_will_change
    (E : Type)
    (earlier later : E)
    (sufficientReason validAt : E → Prop)
    (times : ¬ sufficientReason earlier ∧ sufficientReason later)
    (contractRequirement : ∀ t, validAt t → sufficientReason t)
    : ¬ validAt earlier ∧ sufficientReason later := ⟨fun h => times.1 (contractRequirement earlier h), times.2⟩

/-- ST Suppl. 58.5. The classification already available under error (reply 5). -/
theorem the_age_case_is_grouped_with_defective_consent_through_the_authors_claim_about_insufficient_exercise_of_choice
    (E : Type)
    (party : E)
    (lacksUseOfChoice canGiveConsent valid : E → Prop)
    (underDiscussion : lacksUseOfChoice party)
    (intellectualGround : ∀ x, lacksUseOfChoice x → ¬ canGiveConsent x)
    (contract : ∀ x, valid x → canGiveConsent x)
    : ¬ valid party := fun h => intellectualGround party underDiscussion (contract party h)

end Aquinas.Supplement
