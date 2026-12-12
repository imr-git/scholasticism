import Scholasticism.Aquinas.ChangingEffectsAndAnUnchangingIntention

namespace Aquinas.Prima

/-- ST I. 19.8, arg. 1 The scope of if in Augustine. -/
theorem necessity_in_augustines_conditional_would_reach_each_salvation_absolutely_only_if_its_antecedent_were_also_necessary
    (Kind : Type)
    (wills saved : Kind → Prop)
    (conditional : ∀ w, wills w → saved w)
    (necessaryAntecedent : ∀ w, wills w)
    : ∀ w, saved w := fun w => conditional _ (necessaryAntecedent _)

/-- ST I. 19.8, arg. 2 Can anyone resist his will?. -/
theorem taking_unopposed_willing_to_be_a_natural_cause_of_only_one_kind_would_force_uniform_necessity
    (Kind : Type)
    (effect : Kind)
    (unopposed naturallyFixed absolutelyNecessary : Kind → Prop)
    (romans : unopposed effect)
    (transfer : ∀ x, unopposed x → naturallyFixed x)
    (naturalRule : ∀ x, naturallyFixed x → absolutelyNecessary x)
    : absolutelyNecessary effect := naturalRule _ (transfer _ romans)

/-- ST I. 19.8, arg. 3 Mortality and the inference from a prior condition. -/
theorem necessity_from_an_antecedent_does_not_escape_the_antecedent_without_a_transfer_principle
    (Kind : Type)
    (actual : Kind)
    (willed occurs : Kind → Prop)
    (causal : ∀ w, willed w → occurs w)
    (here : willed actual)
    (transfer : willed actual → (∀ w, willed w))
    : occurs actual ∧ (∀ w, occurs w) := ⟨causal _ here,fun w => causal _ (transfer here w)⟩

/-- ST I. 19.8, s. c. Free choice and counsel. -/
theorem one_good_open_to_deliberative_choice_refutes_universal_necessity_of_all_willed_goods
    (Kind : Type)
    (actual alternative : Kind)
    (goodOccurs willed : Kind → Prop)
    (deliberativeGood : goodOccurs actual ∧ ¬ goodOccurs alternative)
    (provenance : ∀ w, goodOccurs w → willed w)
    : willed actual ∧ ¬ (∀ w, goodOccurs w) := ⟨provenance _ deliberativeGood.1,fun h => deliberativeGood.2 (h _)⟩

/-- ST I. 19.8, co. Why proximate causes alone do not explain contingency. -/
theorem the_instrumental_failure_of_a_plant_explains_a_particular_disappointment_but_cannot_frustrate_an_universal_cause
    (Kind : Type)
    (withering : Kind)
    (frustratesSun withinOrder frustratesUniversal : Kind → Prop)
    (historical : frustratesSun withering)
    (inclusiveOrder : withinOrder withering)
    (incompatible : ∀ x, withinOrder x → ¬ frustratesUniversal x)
    : frustratesSun withering ∧ ¬ (∀ x, frustratesSun x → frustratesUniversal x) := ⟨historical,fun h => incompatible _ inclusiveOrder (h _ historical)⟩

/-- ST I. 19.8, co. Why the mode belongs to what is intended. -/
theorem if_the_mode_were_fixed_only_outside_the_divine_intention_it_would_not_belong_to_the_willed_order_of_the_universe
    (Kind : Type)
    (modeOrder : Kind)
    (includedInIntention whollyIncidental : Kind → Prop)
    (universeOrder : includedInIntention modeOrder)
    (definitionRule : ∀ x, whollyIncidental x → ¬ includedInIntention x)
    : ¬ whollyIncidental modeOrder := fun h => definitionRule _ h universeOrder

/-- ST I. 19.8, co. Effects follow according to the intended mode. -/
theorem intending_a_contingent_effect_includes_the_appointment_of_a_cause_which_can_fail
    (Person Kind : Type)
    (effect : Person)
    (intendedContingently occursContingently : Person → Prop)
    (appoints : Kind → Person → Prop)
    (contingentCause : Kind → Prop)
    (selection : ∀ x, intendedContingently x → (∃ c, appoints c x ∧ contingentCause c))
    (mode : ∀ c x, appoints c x → contingentCause c → occursContingently x)
    (intention : intendedContingently effect)
    : ∃ c, appoints c effect ∧ occursContingently effect := contingency_of_the_mode_willed Person Kind intendedContingently appoints contingentCause occursContingently selection mode effect intention

/-- ST I. 19.8, ad 1 A two-case test of the modal inference. -/
theorem a_valid_conditional_and_an_actual_instance_do_not_make_its_consequent_unconditional
    (actual alternative : Nat)
    (present : actual = 0)
    (absent : alternative = 1)
    : (∀ w : Nat, w = actual → w = 0) ∧ actual = 0 ∧ ¬ (∀ w : Nat, w = 0) ∧ alternative ≠ 0 := by
  subst actual
  subst alternative
  exact ⟨fun _ h => h,rfl,fun h => Nat.one_ne_zero (h 1),Nat.one_ne_zero⟩

/-- ST I. 19.8, ad 2 What resistance would have to frustrate. -/
theorem efficacy_concerning_both_event_and_mode_delivers_the_intended_contingent_mode
    (Kind : Type)
    (effect : Kind)
    (intendedContingently occurs contingent absolutelyNecessary : Kind → Prop)
    (design : intendedContingently effect)
    (effective : ∀ x, intendedContingently x → occurs x ∧ contingent x)
    (distinction : ∀ x, contingent x → ¬ absolutelyNecessary x)
    : occurs effect ∧ ¬ absolutelyNecessary effect := by
  have h := effective _ design
  exact ⟨h.1,distinction _ h.2⟩

/-- ST I. 19.8, ad 3 The mode transmitted by the prior cause. -/
theorem dependence_of_later_on_prior_does_not_make_the_effect_necessary_in_every_order
    (Kind : Type)
    (alternative : Kind)
    (willed occurs : Kind → Prop)
    (causal : ∀ w, willed w → occurs w)
    (absent : ¬ occurs alternative)
    : ¬ (∀ w, occurs w) ∧ ¬ willed alternative := ⟨fun h => absent (h _),fun h => absent (causal _ h)⟩

end Aquinas.Prima
