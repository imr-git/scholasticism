import Scholasticism.Aquinas.SupplementKeysAndRemission

namespace Aquinas.Supplement

/-- ST Suppl. 18.3. Is binding the worsening of a disease? (objection 1). -/
theorem identifying_binding_with_aggravation_would_contradict_the_medicinal_purpose
    (E : Type)
    (binding : E)
    (aggravates medicinal sacramentalUse : E → Prop)
    (assessedAsHarm : aggravates binding)
    (opposition : ∀ x, aggravates x → ¬ medicinal x)
    (purpose : ∀ x, sacramentalUse x → medicinal x)
    : ¬ sacramentalUse binding := fun h => opposition binding assessedAsHarm (purpose binding h)

/-- ST Suppl. 18.3. Whether binding implants guilt (objection 2). -/
theorem a_minister_cannot_bind_by_creating_anothers_fault_if_fault_requires_the_others_choice
    (E : Type)
    (priest penitent : E)
    (imposesFaultByOwnChoice bindsByImposingFault : E → E → Prop)
    (personalFault : ¬ imposesFaultByOwnChoice priest penitent)
    (supposedMethod : ∀ x y, bindsByImposingFault x y → imposesFaultByOwnChoice x y)
    : ¬ bindsByImposingFault priest penitent := fun h => personalFault (supposedMethod priest penitent h)

/-- ST Suppl. 18.3. The Passion and a duty to bear a penalty (objection 3). -/
theorem a_power_derived_from_the_passion_cannot_have_a_wholly_foreign_effect_under_the_stated_derivation_rule
    (E : Type)
    (binding : E)
    (followsPassion effectOfKeys : E → Prop)
    (assumedExclusion : ¬ followsPassion binding)
    (source : ∀ x, effectOfKeys x → followsPassion x)
    : ¬ effectOfKeys binding := fun h => assumedExclusion (source binding h)

/-- ST Suppl. 18.3. Binding on earth and in heaven (contrary argument 1). -/
theorem the_matthaean_commission_links_a_ministerial_binding_to_its_heavenly_correlate
    (E : Type)
    (caseOfBinding : E)
    (boundOnEarth boundInHeaven : E → Prop)
    (earthly : boundOnEarth caseOfBinding)
    (promise : ∀ x, boundOnEarth x → boundInHeaven x)
    : ∃ x, boundOnEarth x ∧ boundInHeaven x := ⟨caseOfBinding, earthly, promise caseOfBinding earthly⟩

/-- ST Suppl. 18.3. A rational power and opposite acts (contrary argument 2). -/
theorem the_rule_for_rational_powers_extends_loosing_to_its_opposite_under_the_contrarys_classification
    (E : Type)
    (keys : E)
    (rational mayLoose mayBind : E → Prop)
    (discernment : rational keys)
    (pardon : mayLoose keys)
    (opposites : ∀ x, rational x → mayLoose x → mayBind x)
    : mayBind keys := opposites keys discernment pardon

/-- ST Suppl. 18.3. The medicinal function of the remainder (reply 1). -/
theorem assigning_a_residual_penalty_to_remove_remaining_impurity_can_be_a_medicinal_act
    (E : Type)
    (residual : E)
    (assigned removesImpurity medicinal : E → Prop)
    (assignment : assigned residual)
    (purgation : removesImpurity residual)
    (remedy : ∀ x, removesImpurity x → medicinal x)
    : assigned residual ∧ medicinal residual := ⟨assignment, remedy residual purgation⟩

/-- ST Suppl. 18.3. Another kind of obstacle to entry (reply 2). -/
theorem binding_to_a_penalty_can_be_exercised_without_imposing_a_fault
    (E F : Type)
    (minister : E)
    (remedy : F)
    (assigns bindsTo : E → F → Prop)
    (producesFault : E → Prop)
    (selection : assigns minister remedy)
    (specification : ∀ x p, assigns x p → bindsTo x p)
    (personalGuilt : ¬ producesFault minister)
    : bindsTo minister remedy ∧ ¬ producesFault minister := determining_a_particular_penalty_differs_from_causing_guilt E F minister remedy assigns bindsTo producesFault selection specification personalGuilt

/-- ST Suppl. 18.3. An obligation to conformity (reply 3). -/
theorem conformity_to_the_passion_gives_a_ground_for_an_obligation_to_bear_a_penalty
    (E : Type)
    (penalty : E)
    (conformsToPassion requiredForConformity : E → Prop)
    (wayOfConformity : conformsToPassion penalty)
    (obligation : ∀ x, conformsToPassion x → requiredForConformity x)
    : ∃ x, requiredForConformity x := ⟨penalty, obligation penalty wayOfConformity⟩

/-- ST Suppl. 18.4. What the canons leave to judgment (objection 1). -/
theorem a_canon_that_leaves_a_case_undetermined_proves_the_need_for_judgment_without_proving_that_any_choice_is_valid
    (E F : Type)
    (caseAtIssue : E)
    (first second : F)
    (permittedResponse : E → F → Prop)
    (firstAllowed : permittedResponse caseAtIssue first)
    (secondAllowed : permittedResponse caseAtIssue second)
    (alternatives : first ≠ second)
    : ¬ (∀ x y, permittedResponse caseAtIssue x → permittedResponse caseAtIssue y → x = y) := fun h => alternatives (h first second firstAllowed secondAllowed)

/-- ST Suppl. 18.4. What was praised in the steward (objection 2). -/
theorem praise_of_one_generous_remission_does_not_make_every_larger_remission_prudent
    (E : Type)
    (stewardAct excessive : E)
    (praised prudent : E → Prop)
    (amount : E → Nat)
    (parable : praised stewardAct)
    (larger : amount stewardAct < amount excessive)
    (badCase : ¬ prudent excessive)
    : ¬ (∀ x y, praised x → amount x < amount y → prudent y) := fun h => badCase (h stewardAct excessive parable larger)

/-- ST Suppl. 18.4. The woman in John 8 (objection 3). -/
theorem christs_mitigation_transfers_to_a_vicar_only_if_the_vicar_has_the_same_discretion
    (E : Type)
    (christ vicar : E)
    (mayRemitAll : E → Prop)
    (imitates : E → E → Prop)
    (john : mayRemitAll christ)
    (representation : imitates vicar christ)
    (transfer : ∀ x y, imitates x y → mayRemitAll y → mayRemitAll x)
    : mayRemitAll vicar := transfer vicar christ representation john

/-- ST Suppl. 18.4. Gregory’s criterion of true penance (contrary argument 1). -/
theorem measuring_a_penance_under_a_rule_from_the_fathers_excludes_unrestricted_choice_when_a_measure_is_unsuitable
    (E : Type)
    (unsuitable : E)
    (accordsWithOffense validMeasure : E → Prop)
    (mismatch : ¬ accordsWithOffense unsuitable)
    (gregory : ∀ x, validMeasure x → accordsWithOffense x)
    : ¬ (∀ x, validMeasure x) := fun every => mismatch (gregory unsuitable (every unsuitable))

/-- ST Suppl. 18.4. The necessity of discretion (contrary argument 2). -/
theorem the_possibility_of_an_indiscreet_measure_refutes_complete_arbitrariness
    (E : Type)
    (choice : E)
    (indiscreet permissible : E → Prop)
    (error : indiscreet choice)
    (discernment : ∀ x, indiscreet x → ¬ permissible x)
    : ¬ (∀ x, permissible x) := fun allChoices => discernment choice error (allChoices choice)

/-- ST Suppl. 18.4. A regulated judgment (reply 1). -/
theorem discretion_governed_by_divine_direction_excludes_a_deliberately_unguided_measure
    (E : Type)
    (act : E)
    (guided lawfulExercise : E → Prop)
    (withoutDirection : ¬ guided act)
    (ministerialRule : ∀ x, lawfulExercise x → guided x)
    : ¬ lawfulExercise act := fun h => withoutDirection (ministerialRule act h)

/-- ST Suppl. 18.4. Prudence in remitting a debt (reply 2). -/
theorem praise_for_prudence_identifies_a_condition_other_than_the_amount_remitted
    (E : Type)
    (prudentSmall indiscreetLarge : E)
    (amount : E → Nat)
    (praiseworthy : E → Prop)
    (larger : amount prudentSmall < amount indiscreetLarge)
    (commended : praiseworthy prudentSmall)
    (lackOfDiscretion : ¬ praiseworthy indiscreetLarge)
    : ¬ (∀ x y, amount x < amount y → praiseworthy x → praiseworthy y) := fun h => lackOfDiscretion (h prudentSmall indiscreetLarge larger commended)

/-- ST Suppl. 18.4. The power of excellence (reply 3). -/
theorem action_from_excellence_and_action_from_ministry_need_not_have_the_same_scope
    (E : Type)
    (christ priest : E)
    (canRemitAtOwnDiscretion holdsExcellence : E → Prop)
    (powerOfChrist : canRemitAtOwnDiscretion christ)
    (limitation : ∀ x, canRemitAtOwnDiscretion x → holdsExcellence x)
    (isMinisterOnly : ¬ holdsExcellence priest)
    : canRemitAtOwnDiscretion christ ∧ ¬ canRemitAtOwnDiscretion priest := ⟨powerOfChrist, fun h => isMinisterOnly (limitation priest h)⟩

end Aquinas.Supplement
