import Scholasticism.Aquinas.SupplementRelativeSignAndBaptism

namespace Aquinas.Supplement

/-- ST Suppl. 66.5. The restrictive language of a decretal (objection 1). -/
theorem a_decretal_comparing_two_difficult_dispensations_excludes_all_authority_only_if_difficulty_means_impossibility
    (E : Type)
    (caseAtIssue : E)
    (difficult impossible : E → Prop)
    (strictPractice : difficult caseAtIssue)
    (proposedReading : ∀ x, difficult x → impossible x)
    : impossible caseAtIssue := proposedReading caseAtIssue strictPractice

/-- ST Suppl. 66.5. The apostolic qualification for overseers (objection 2). -/
theorem canonical_authorship_alone_excludes_dispensation_only_if_every_apostolic_rule_is_so_established_that_it_cannot_be_changed
    (E : Type)
    (rule : E)
    (inCanon intrinsicallyUnchangeable : E → Prop)
    (canonicalRule : inCanon rule)
    (allegedUniformity : ∀ x, inCanon x → intrinsicallyUnchangeable x)
    : intrinsicallyUnchangeable rule := allegedUniformity rule canonicalRule

/-- ST Suppl. 66.5. The sacrament’s essential sign (objection 3). -/
theorem a_rule_about_the_essential_sign_applies_to_an_impediment_only_if_that_impediment_removes_the_operative_sacramental_sign
    (E : Type)
    (candidate : E)
    (losesEssentialSign validlyReceivesCharacter : E → Prop)
    (claimedDefect : losesEssentialSign candidate)
    (essentiality : ∀ x, losesEssentialSign x → ¬ validlyReceivesCharacter x)
    : ¬ validlyReceivesCharacter candidate := essentiality candidate claimedDefect

/-- ST Suppl. 66.5. Is a dispensation evidence of an irrational rule (objection 4). -/
theorem a_rule_generally_reasonable_can_be_rationally_suspended_in_a_case_with_materially_different_circumstances
    (E : Type)
    (ordinary exceptional : E)
    (reasonForRule : E → Prop)
    (ordinaryCase : reasonForRule ordinary)
    (exceptionalCase : ¬ reasonForRule exceptional)
    : (∃ x, reasonForRule x) ∧ ¬ (∀ x, reasonForRule x) := ⟨⟨ordinary, ordinaryCase⟩, fun h => exceptionalCase (h exceptional)⟩

/-- ST Suppl. 66.5. The reported Palermo precedent (contrary argument 1). -/
theorem the_report_about_lucius_provides_a_counterexample_to_the_claim_that_no_pope_can_dispense
    (E : Type)
    (bishopOfPalermo : E)
    (coveredByBar receivedDispensation : E → Prop)
    (precedent : coveredByBar bishopOfPalermo ∧ receivedDispensation bishopOfPalermo)
    : ¬ (∀ x, coveredByBar x → ¬ receivedDispensation x) := fun h => h bishopOfPalermo precedent.1 precedent.2

/-- ST Suppl. 66.5. The limit in the canon attributed to Martin (contrary argument 2). -/
theorem the_permission_to_go_as_far_as_subdiaconate_in_necessity_does_not_extend_to_every_higher_order
    (E : Type)
    (subdiaconate higher : E)
    (reachableUnderCanon : E → Prop)
    (permittedLevel : reachableUnderCanon subdiaconate)
    (boundary : ¬ reachableUnderCanon higher)
    : (∃ x, reachableUnderCanon x) ∧ ¬ (∀ x, reachableUnderCanon x) := ⟨⟨subdiaconate, permittedLevel⟩, fun h => boundary (h higher)⟩

inductive DispensationalOffice where | pope | bishop
inductive OrderGradeForDispensation where | minor | major
def historicallyAuthorizedInOrders (office : DispensationalOffice) (grade : OrderGradeForDispensation)
    (religiousService widerOpinion : Bool) : Bool :=
  match office, grade with
  | .pope, _ | .bishop, .minor => true
  | .bishop, .major => religiousService && widerOpinion
theorem the_ordinary_rule_and_the_reported_wider_view_differ_only_for_bishops_major_orders_and_religious_service
    (office : DispensationalOffice) (grade : OrderGradeForDispensation) (religiousService : Bool) :
    historicallyAuthorizedInOrders office grade religiousService false ≠
      historicallyAuthorizedInOrders office grade religiousService true ↔
      office = .bishop ∧ grade = .major ∧ religiousService = true := by
  cases office <;> cases grade <;> cases religiousService <;> simp [historicallyAuthorizedInOrders]

/-- ST Suppl. 66.5. What the decretal is taken to settle (reply 1). -/
theorem equal_difficulty_of_dispensation_for_valid_and_de_facto_unions_does_not_remove_an_existing_dispensatory_power
    (E : Type)
    (first second : E)
    (difficulty : E → Nat)
    (competentToDispense : E → Prop)
    (parity : difficulty first = difficulty second)
    (retainedPower : competentToDispense second)
    : difficulty first = difficulty second ∧ ¬ (∀ x, ¬ competentToDispense x) := ⟨parity, fun h => h second retainedPower⟩

/-- ST Suppl. 66.5. Distinguishing the apostolic enactment (reply 2). -/
theorem authority_over_apostolic_discipline_need_not_extend_to_elements_necessary_for_faith_or_sacraments
    (E : Type)
    (discipline essential : E)
    (subjectToDispensationByPrimate : E → Prop)
    (disciplineCase : subjectToDispensationByPrimate discipline)
    (essentialLimit : ¬ subjectToDispensationByPrimate essential)
    : discipline ≠ essential := fun h => essentialLimit (h ▸ disciplineCase)

/-- ST Suppl. 66.5. The distinction among significations (reply 3). -/
theorem an_irregularity_that_leaves_the_operating_sacramental_sign_intact_does_not_remove_an_essential_condition_for_the_character
    (E : Type)
    (candidate : E)
    (irregular operatesSacramentally : E → Prop)
    (caseAtIssue : irregular candidate ∧ operatesSacramentally candidate)
    : ¬ (∀ x, irregular x → ¬ operatesSacramentally x) := fun h => h candidate caseAtIssue.1 caseAtIssue.2

/-- ST Suppl. 66.5. General legislation and a particular dispensation (reply 4). -/
theorem a_sound_rule_for_the_ordinary_case_does_not_force_the_same_decision_in_a_case_outside_its_grounds
    (E : Type)
    (caseAtIssue : E)
    (satisfiesOrdinaryGround exceptionReason : E → Prop)
    (unusualCase : ¬ satisfiesOrdinaryGround caseAtIssue ∧ exceptionReason caseAtIssue)
    : ¬ (∀ x, exceptionReason x → satisfiesOrdinaryGround x) := fun h => unusualCase.1 (h caseAtIssue unusualCase.2)

end Aquinas.Supplement
