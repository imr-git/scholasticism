import Scholasticism.Aquinas.PreventingAnEventAndUndoingItsPast

namespace Aquinas.Prima

/-- ST I. 25.5, arg. 1 The range of what was foreseen. -/
theorem foreknowledge_of_only_the_actual_works_restricts_power_only_if_ability_entails_actual_prediction
    (Kind : Type)
    (canDo foreseen enactedWork : Kind → Prop)
    (restriction : ∀ e, canDo e → foreseen e)
    (factivity : ∀ e, foreseen e → enactedWork e)
    : (∀ e, canDo e → enactedWork e) ∧ ¬ (∃ e, canDo e ∧ ¬ enactedWork e) := ⟨fun e h => factivity _ (restriction _ h),fun ex => by obtain ⟨e,c,d⟩ := ex; exact d (factivity _ (restriction _ c))⟩

/-- ST I. 25.5, arg. 2 What God owes. -/
theorem confining_possible_works_to_present_obligations_forces_them_all_into_the_actual_order
    (Kind : Type)
    (possible owed enactedWork : Kind → Prop)
    (priorDuty : ∀ e, possible e → owed e)
    (actualDuty : ∀ e, owed e → enactedWork e)
    : (∀ e, possible e → enactedWork e) ∧ (∀ e, (¬ enactedWork e) → ¬ possible e) := ⟨fun _ h => actualDuty _ (priorDuty _ h),fun _ n h => n (actualDuty _ (priorDuty _ h))⟩

/-- ST I. 25.5, arg. 3 Which things an arrangement fits. -/
theorem a_unique_fitting_order_for_these_things_would_exhaust_power_only_if_the_things_themselves_are_fixed
    (Kind : Type)
    (actualThings actualOrder : Kind)
    (fits : Kind → Kind → Prop)
    (possible : Kind → Prop)
    (fixedThings : ∀ o, possible o → fits o actualThings)
    (determinate : ∀ o, fits o actualThings → o = actualOrder)
    : (∀ o, possible o → o = actualOrder) ∧ ¬ (∃ o, possible o ∧ o ≠ actualOrder) := ⟨fun o h => determinate _ (fixedThings _ h),fun ex => by obtain ⟨o,h,d⟩ := ex; exact d (determinate _ (fixedThings _ h))⟩

/-- ST I. 25.5, s. c. The conditional at the arrest. -/
theorem the_unrequested_legions_disprove_the_identity_of_ability_and_performance_for_petition_and_assistance
    (Person Kind : Type)
    (son father : Person)
    (petition relief : Kind)
    (canDo did : Person → Kind → Prop)
    (prayer : canDo son petition)
    (unasked : ¬ did son petition)
    (assistance : canDo father relief)
    (withheld : ¬ did father relief)
    : ¬ (∀ w, canDo son w → did son w) ∧ ¬ (∀ w, canDo father w → did father w) := by
  have h := Lombard.matthews_legions_supply_an_unexercised_ability_for_both_the_request_and_the_response son father petition relief canDo did prayer unasked assistance withheld
  obtain ⟨w,c,n⟩ := h.1
  obtain ⟨v,d,m⟩ := h.2
  exact ⟨fun r => n (r _ c),fun r => m (r _ d)⟩

/-- ST I. 25.5, co. The olive seed and alternative orders. -/
theorem two_distinct_orders_fitting_the_end_refute_a_necessitating_rule_from_one_natural_mode_of_production
    (Kind : Type)
    (chosen other : Kind)
    (fitting possible enacted : Kind → Prop)
    (distinct : other ≠ chosen)
    (alternativeFitness : fitting other)
    (wisdom : ∀ w, fitting w → possible w)
    (actualOrder : ∀ w, enacted w → w = chosen)
    : (∃ w, possible w ∧ ¬ enacted w) ∧ ¬ (∀ w, possible w → enacted w) := by
  have h := other_fitting_orders_are_within_divine_power Kind chosen other fitting possible enacted distinct alternativeFitness wisdom actualOrder
  obtain ⟨w,p,n⟩ := h
  exact ⟨⟨w,p,n⟩,fun r => n (r _ p)⟩

/-- ST I. 25.5, ad 1 Foresight under a different supposition. -/
theorem an_alternative_order_can_contain_a_foreseen_work_without_making_it_part_of_the_actual_decree
    (Kind : Type)
    (actual other : Kind)
    (foreseen enactedWork : Kind → Prop)
    (omitted : ¬ enactedWork actual)
    (alternative : enactedWork other)
    (factivity : ∀ o, foreseen o → enactedWork o)
    (foresight : ∀ o, enactedWork o → foreseen o)
    : (∃ o, enactedWork o ∧ foreseen o) ∧ ¬ foreseen actual ∧ actual ≠ other := by
  have h := Lombard.an_alternative_work_can_be_foreknown_there_without_being_foreknown_as_actual actual other foreseen enactedWork omitted alternative factivity foresight
  exact ⟨h.1,h.2,fun e => omitted (e.symm ▸ alternative)⟩

/-- ST I. 25.5, ad 1 Execution and command. -/
theorem an_unperformed_possible_work_separates_absolute_power_from_the_execution_of_an_actual_command
    (Kind : Type)
    (alternative : Kind)
    (willed performed possible : Kind → Prop)
    (efficacy : ∀ w, willed w → performed w)
    (actuality : ∀ w, performed w → possible w)
    (capacity : possible alternative)
    (unchosen : ¬ willed alternative)
    : (∀ w, willed w → possible w) ∧ ¬ (∀ w, possible w → willed w) ∧ (∃ w, possible w ∧ ¬ willed w) := by
  have h := Lombard.the_works_willed_form_a_proper_part_of_the_works_within_power_under_lombards_unperformed_alternative alternative willed performed possible efficacy actuality capacity unchosen
  exact ⟨h.1,h.2,⟨_,capacity,unchosen⟩⟩

/-- ST I. 25.5, ad 2 The scope of can and is just. -/
theorem what_would_be_just_if_done_can_exceed_what_the_present_order_requires
    (Kind : Type)
    (alternative : Kind)
    (wouldBeJust owed performed : Kind → Prop)
    (fitting : wouldBeJust alternative)
    (omitted : ¬ performed alternative)
    (discharge : ∀ x, owed x → performed x)
    : (wouldBeJust alternative ∧ ¬ owed alternative) ∧ ¬ (∀ x, wouldBeJust x → owed x) := by
  have h := Lombard.conditional_justice_of_an_alternative_does_not_make_it_obligatory alternative wouldBeJust owed performed fitting omitted discharge
  exact ⟨h,fun r => h.2 (r _ h.1)⟩

/-- ST I. 25.5, ad 3 Changing the terms of the order. -/
theorem the_unique_order_fitting_one_collection_leaves_room_for_another_good_order_of_a_different_collection
    (Kind : Type)
    (firstThings otherThings firstOrder otherOrder : Kind)
    (fits : Kind → Kind → Prop)
    (uniqueFirst : ∀ o, fits o firstThings → o = firstOrder)
    (otherFits : fits otherOrder otherThings)
    (distinct : otherOrder ≠ firstOrder)
    : otherThings ≠ firstThings ∧ ¬ fits otherOrder firstThings ∧ (∃ o c, fits o c ∧ o ≠ firstOrder) := by
  have n : ¬ fits otherOrder firstThings := fun h => distinct (uniqueFirst _ h)
  exact ⟨fun e => n (e ▸ otherFits),n,⟨_,_,otherFits,distinct⟩⟩

end Aquinas.Prima
