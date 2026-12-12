import Scholasticism.Aquinas.SupplementGraceAndTheDegreesOfOrder

namespace Aquinas.Supplement

/-- ST Suppl. 35.3. Active power possessed in its own right (objection 1). -/
theorem divine_active_power_without_reception_defeats_only_an_unrestricted_dependency_of_every_active_power
    (E : Type)
    (god : E)
    (hasActivePower hasReceptivePower : E → Prop)
    (divineCase : hasActivePower god ∧ ¬ hasReceptivePower god)
    : ¬ (∀ x, hasActivePower x → hasReceptivePower x) := fun h => divineCase.2 (h god divineCase.1)

/-- ST Suppl. 35.3. Mistaken belief about baptism (objection 2). -/
theorem under_the_baptismal_prerequisite_a_reasonable_false_belief_does_not_supply_actual_ordination
    (E : Type)
    (presumedPriest : E)
    (reasonablyBelievesBaptized baptized actuallyOrdained : E → Prop)
    (mistake : reasonablyBelievesBaptized presumedPriest ∧ ¬ baptized presumedPriest)
    (requisite : ∀ x, actuallyOrdained x → baptized x)
    : reasonablyBelievesBaptized presumedPriest ∧ ¬ actuallyOrdained presumedPriest := ⟨mistake.1, fun h => mistake.2 (requisite presumedPriest h)⟩

/-- ST Suppl. 35.3. Baptism as the door (contrary argument 1). -/
theorem the_gateway_role_of_baptism_applies_to_orders_as_one_of_the_other_sacraments
    (E F : Type)
    (person : E)
    (orders : F)
    (otherSacrament : F → Prop)
    (receives : E → F → Prop)
    (baptized : E → Prop)
    (kind : otherSacrament orders)
    (gateway : ∀ x r, otherSacrament r → receives x r → baptized x)
    (ordination : receives person orders)
    : baptized person := gateway person orders kind ordination

/-- ST Suppl. 35.3. The source of an active power (reply 1). -/
theorem a_derived_active_power_presupposes_a_capacity_to_receive_it_without_imposing_that_requirement_on_self_possessed_power
    (E : Type)
    (person god : E)
    (activeFromAnother receptiveForPower active : E → Prop)
    (humanOrigin : activeFromAnother person)
    (dependence : ∀ x, activeFromAnother x → receptiveForPower x)
    (divineCase : active god ∧ ¬ receptiveForPower god)
    : receptiveForPower person ∧ ¬ (∀ x, active x → receptiveForPower x) := ⟨dependence person humanOrigin, fun h => divineCase.2 (h god divineCase.1)⟩

/-- ST Suppl. 35.3. A defect of conferral and the limits of the conclusion (reply 2). -/
theorem a_missing_ordination_can_propagate_through_an_attempted_episcopal_conferral
    (E : Type)
    (supposedBishop candidate : E)
    (baptized hasOrders : E → Prop)
    (validlyOrdains : E → E → Prop)
    (defect : ¬ baptized supposedBishop)
    (baptismNecessary : ∀ x, hasOrders x → baptized x)
    (conferral : ∀ x y, validlyOrdains x y → hasOrders x)
    : ¬ hasOrders supposedBishop ∧ ¬ validlyOrdains supposedBishop candidate := ⟨fun h => defect (baptismNecessary supposedBishop h), fun h => defect (baptismNecessary supposedBishop (conferral supposedBishop candidate h))⟩

/-- ST Suppl. 35.4. A supposed intermediate prerequisite (objection 1). -/
theorem confirmation_is_required_for_orders_if_the_three_characters_form_one_unbroken_chain_of_receptive_prerequisites
    (E : Type)
    (ordinand : E)
    (ordered confirmed baptized : E → Prop)
    (last : ordered ordinand)
    (allegedLink : ∀ x, ordered x → confirmed x)
    (firstLink : ∀ x, confirmed x → baptized x)
    : confirmed ordinand ∧ baptized ordinand := ⟨allegedLink ordinand last, firstLink ordinand (allegedLink ordinand last)⟩

/-- ST Suppl. 35.4. The fitness of the minister (objection 2). -/
theorem the_fitting_strength_of_one_who_strengthens_others_supports_confirmation_as_preparation
    (E : Type)
    (minister : E)
    (strengthensOthers shouldBeStrengthened fittinglyConfirmed : E → Prop)
    (office : strengthensOthers minister)
    (exampleRule : ∀ x, strengthensOthers x → shouldBeStrengthened x)
    (sacramentalStrength : ∀ x, shouldBeStrengthened x → fittinglyConfirmed x)
    : fittinglyConfirmed minister := sacramentalStrength minister (exampleRule minister office)

/-- ST Suppl. 35.4. From John to Pentecost (contrary argument 1). -/
theorem a_power_received_before_confirmation_rules_out_confirmation_as_its_universal_prerequisite
    (beforeAscension afterAscension : Nat)
    (hasOrderAt confirmedAt : Nat → Prop)
    (chronology : beforeAscension < afterAscension)
    (john : hasOrderAt beforeAscension)
    (laterConfirmation : ∀ t, confirmedAt t → afterAscension ≤ t)
    : ¬ (∀ t, hasOrderAt t → confirmedAt t) := fun h => (Nat.not_le_of_gt chronology) (laterConfirmation beforeAscension (h beforeAscension john))

/-- ST Suppl. 35.4. The two links have different functions (reply 1). -/
theorem baptismal_receptivity_can_ground_two_sacraments_without_confirmation_grounding_reception_of_orders
    (E : Type)
    (candidate : E)
    (baptized confirmed receivesOrders : E → Prop)
    (orderCase : receivesOrders candidate ∧ ¬ confirmed candidate)
    (gateway : ∀ x, receivesOrders x → baptized x)
    : baptized candidate ∧ ¬ (∀ x, receivesOrders x → confirmed x) := confirmation_may_be_fitting_without_being_necessary_for_validity E candidate baptized confirmed receivesOrders orderCase.1 gateway orderCase.2

/-- ST Suppl. 35.4. What the fitness argument establishes (reply 2). -/
theorem a_fitting_preparation_can_be_absent_from_an_otherwise_valid_candidate
    (E : Type)
    (candidate : E)
    (receivesOrders confirmed fittingPreparation : E → Prop)
    (validCase : receivesOrders candidate ∧ ¬ confirmed candidate)
    (fittingness : ∀ x, receivesOrders x → fittingPreparation x)
    : fittingPreparation candidate ∧ ¬ confirmed candidate := ⟨fittingness candidate validCase.1, validCase.2⟩

/-- ST Suppl. 35.5. A fortiori from a sacrament of another kind (objection 1). -/
theorem greater_similarity_between_orders_yields_an_antecedent_condition_only_if_receptivity_tracks_kind_similarity
    (E : Type)
    (baptism lower higher : E)
    (closerFor : E → E → E → Prop)
    (prerequisites : E → E → Prop)
    (sameKind : closerFor lower baptism higher)
    (previous : prerequisites baptism higher)
    (transfer : ∀ x y r, closerFor x y r → prerequisites y r → prerequisites x r)
    : prerequisites lower higher := transfer lower baptism higher sameKind previous

/-- ST Suppl. 35.5. Climbing through grades (objection 2). -/
theorem a_higher_grade_requires_all_prior_grades_if_the_grades_are_successive_stages_of_one_motion
    (E : Type)
    (lower higher : E)
    (beforeInOneMotion : E → E → Prop)
    (received : E → Prop)
    (succession : beforeInOneMotion lower higher)
    (passage : ∀ x y, beforeInOneMotion x y → received y → received x)
    (finalStage : received higher)
    : received lower := passage lower higher succession finalStage

/-- ST Suppl. 35.5. Supplying the omission (contrary argument 1). -/
theorem the_practice_of_supplying_a_missing_lower_order_without_reordination_rules_out_its_necessity_for_the_higher
    (E : Type)
    (missingLower : E)
    (essentialToHigher requiresReordination : E → Prop)
    (historicalPractice : ¬ requiresReordination missingLower)
    (sacramentalRule : ∀ x, essentialToHigher x → requiresReordination x)
    : ¬ essentialToHigher missingLower := fun h => historicalPractice (sacramentalRule missingLower h)

/-- ST Suppl. 35.5. Resemblance and the potency for an act (reply 1). -/
theorem the_baptismal_capacity_to_receive_orders_is_a_different_relation_from_resemblance_between_two_orders
    (E : Type)
    (baptism lower higher : E)
    (similar enablesReception : E → E → Prop)
    (sameKind : similar lower higher)
    (distinctPowers : enablesReception baptism higher ∧ ¬ enablesReception lower higher)
    : enablesReception baptism higher ∧ ¬ (∀ x y, similar x y → enablesReception x y) := ⟨distinctPowers.1, fun h => distinctPowers.2 (h lower higher sameKind)⟩

/-- ST Suppl. 35.5. Rank without a journey through lower grades (reply 2). -/
theorem grades_of_different_beings_do_not_require_a_history_of_passing_through_each_lower_kind
    (E F : Type)
    (angel : E)
    (humanKind angelKind : F)
    (higherThan : F → F → Prop)
    (wasOfKind : E → F → Prop)
    (hierarchy : higherThan angelKind humanKind)
    (presentKind : wasOfKind angel angelKind)
    (neverHuman : ¬ wasOfKind angel humanKind)
    : ¬ (∀ x u v, higherThan u v → wasOfKind x u → wasOfKind x v) := fun h => neverHuman (h angel angelKind humanKind hierarchy presentKind)

end Aquinas.Supplement
