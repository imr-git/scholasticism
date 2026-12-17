import Scholasticism.Aquinas.ImmediateDesignAndTheWorkOfMinisters

namespace Aquinas.Prima

/-- ST I. 22.4, arg. 1 From an antecedent that already exists. -/
theorem a_fixed_prior_cause_entails_unqualified_necessity_only_if_the_same_prior_condition_holds_in_every_case
    (Kind : Type)
    (provided happens : Kind → Prop)
    (infallible : ∀ w, provided w → happens w)
    (immobilityReadAbsolutely : ∀ w, provided w)
    : ∀ w, happens w := necessity_in_augustines_conditional_would_reach_each_salvation_absolutely_only_if_its_antecedent_were_also_necessary Kind provided happens infallible immobilityReadAbsolutely

/-- ST I. 22.4, arg. 2 A provider secures the intended work. -/
theorem highest_power_would_impose_necessity_if_success_of_every_plan_required_that_its_object_could_not_be_otherwise
    (Kind : Type)
    (planned secure necessary : Kind → Prop)
    (care : ∀ x, planned x → secure x)
    (transfer : ∀ x, secure x → necessary x)
    : ∀ x, planned x → necessary x := fun e h => transfer _ (care _ h)

/-- ST I. 22.4, arg. 3 Fate proceeding from providence. -/
theorem boethiuss_indissoluble_connection_of_causes_excludes_contingency_only_if_stability_of_order_transfers_to_each_effect
    (Kind : Type)
    (event chain : Kind)
    (belongs : Kind → Kind → Prop)
    (stable necessary : Kind → Prop)
    (connection : belongs event chain)
    (origin : stable chain)
    (transfer : ∀ e c, belongs e c → stable c → necessary e)
    : necessary event := transfer _ _ connection origin

/-- ST I. 22.4, s. c. Dionysius on provision for independent beings. -/
theorem preserving_a_naturally_contingent_mode_supplies_a_counterexample_to_necessitating_everything
    (Kind : Type)
    (event : Kind)
    (naturallyContingent provided remainsContingent necessary : Kind → Prop)
    (nature : naturallyContingent event)
    (care : provided event)
    (dionysius : ∀ x, provided x → naturallyContingent x → remainsContingent x)
    (modes : ∀ x, remainsContingent x → ¬ necessary x)
    : ¬ (∀ x, provided x → necessary x) := fun r => modes _ (dionysius _ care nature) (r _ care)

/-- ST I. 22.4, co. A complete order with two modes. -/
theorem different_assigned_causes_realize_both_modes_in_an_order_intended_to_include_both
    (Person Kind : Type)
    (firmEvent openEvent : Person)
    (intendedFirm intendedOpen happensFirm happensOpen : Person → Prop)
    (assigned : Kind → Person → Prop)
    (firm openCause : Kind → Prop)
    (both : intendedFirm firmEvent ∧ intendedOpen openEvent)
    (fixedAssignment : ∀ x, intendedFirm x → (∃ c, assigned c x ∧ firm c))
    (openAssignment : ∀ x, intendedOpen x → (∃ c, assigned c x ∧ openCause c))
    (participation : ∀ c x, assigned c x → (firm c → happensFirm x) ∧ (openCause c → happensOpen x))
    : (∃ x, happensFirm x) ∧ (∃ x, happensOpen x) := by
  have h := providence_orders_different_modes_of_event Person Kind intendedFirm intendedOpen happensFirm happensOpen assigned firm openCause fixedAssignment openAssignment participation
  exact ⟨⟨firmEvent,h.1 _ both.1⟩,⟨openEvent,h.2 _ both.2⟩⟩

/-- ST I. 22.4, ad 1 What counts as fulfilling the plan. -/
theorem an_infallibly_realized_order_can_include_an_event_willed_to_happen_contingently
    (Kind : Type)
    (event : Kind)
    (providedContingently occurs contingent necessary : Kind → Prop)
    (design : providedContingently event)
    (effective : ∀ x, providedContingently x → occurs x ∧ contingent x)
    (exclusive : ∀ x, contingent x → ¬ necessary x)
    : occurs event ∧ ¬ (∀ x, providedContingently x → necessary x) := by
  have h := efficacy_concerning_both_event_and_mode_delivers_the_intended_contingent_mode Kind event providedContingently occurs contingent necessary design effective exclusive
  exact ⟨h.1,fun r => h.2 (r _ design)⟩

/-- ST I. 22.4, ad 2 An invariant with unequal values. -/
theorem stability_of_the_correspondence_between_planned_and_actual_modes_is_compatible_with_two_different_actual_modes
    (Person Kind : Type)
    (one other : Person)
    (assigned actual : Person → Kind)
    (stable : ∀ e, actual e = assigned e)
    (difference : assigned one ≠ assigned other)
    : actual one ≠ actual other ∧ ¬ (∀ e, actual e = actual one) := by
  have d : actual one ≠ actual other := fun h => difference ((stable _).symm.trans (h.trans (stable _)))
  exact ⟨d,fun unif => d (unif _).symm⟩

/-- ST I. 22.4, ad 3 Why Boethius’s certainty reaches the mode. -/
theorem a_universal_provider_can_order_the_mode_of_an_effect_when_a_particular_provider_controls_only_the_effect_in_a_limited_domain
    (Kind : Type)
    (proximateMode : Kind)
    (belongsToBeing inUniversalPlan inLocalPlan controlsConditions : Kind → Prop)
    (modeOfBeing : belongsToBeing proximateMode)
    (universal : ∀ m, belongsToBeing m → inUniversalPlan m)
    (limited : ∀ m, inLocalPlan m → controlsConditions m)
    (limit : ¬ controlsConditions proximateMode)
    : inUniversalPlan proximateMode ∧ ¬ inLocalPlan proximateMode := ⟨universal _ modeOfBeing,fun h => limit (limited _ h)⟩

end Aquinas.Prima
