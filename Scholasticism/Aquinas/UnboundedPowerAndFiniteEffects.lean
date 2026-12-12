import Scholasticism.Lombard.IntrinsicPropertiesArguments
import Scholasticism.Aquinas.ActingReceivingAndExecutingAnIntention

namespace Aquinas.Prima

/-- ST I. 25.2, arg. 1 Incomplete in what respect. -/
theorem the_incompleteness_of_quantitative_infinity_excludes_infinite_power_only_under_a_uniform_reading
    (Kind : Type)
    (power : Kind)
    (infinite alwaysFurther incomplete : Kind → Prop)
    (uniform : ∀ x, infinite x → alwaysFurther x)
    (extension : ∀ x, alwaysFurther x → incomplete x)
    (perfect : ¬ incomplete power)
    : ¬ infinite power := fun h => perfect (extension _ (uniform _ h))

/-- ST I. 25.2, arg. 2 Measuring a power by one effect. -/
theorem exact_manifestation_in_one_effect_would_transfer_the_agents_infinity_to_a_created_effect
    (Person Kind : Type)
    (god : Person)
    (infinite : Person → Prop)
    (produced unbounded : Kind → Prop)
    (fullExpression : ∀ x, infinite x → (∃ e, produced e ∧ unbounded e))
    (limits : ∀ e, produced e → ¬ unbounded e)
    : ¬ infinite god := by
  intro h
  obtain ⟨e, made, openEnded⟩ := fullExpression god h
  exact limits e made openEnded

/-- ST I. 25.2, arg. 3 What a temporal effect shows about its mover. -/
theorem successive_motion_excludes_infinite_power_if_the_bodily_speed_rule_is_applied_to_every_mover
    (Person Kind : Type)
    (god : Person)
    (spirit body : Kind)
    (moves : Person → Kind → Prop)
    (takesTime traversesSpace : Kind → Prop)
    (infinite : Person → Prop)
    (actions : moves god spirit ∧ moves god body)
    (creaturely : takesTime spirit ∧ takesTime body ∧ traversesSpace body)
    (speedRule : ∀ p x, infinite p → moves p x → ¬ takesTime x)
    : ¬ infinite god ∧ (takesTime spirit ∧ traversesSpace body) := ⟨fun h => speedRule _ _ h actions.1 creaturely.1,creaturely.1,creaturely.2.2⟩

/-- ST I. 25.2, s. c. Hilary on where the divine power is present. -/
theorem hilarys_argument_against_spatial_confinement_and_the_summas_inference_from_immeasurability_have_different_premises
    (Person Kind : Type)
    (here there : Kind)
    (body god : Person)
    (present : Person → Kind → Prop)
    (manifest : Kind → Prop)
    (measured finitelyBounded : Person → Prop)
    (apart : here ≠ there)
    (bodyHere : present body here)
    (confined : ∀ p q, present body p → p ≠ q → ¬ present body q)
    (throughOwn : ∀ p, manifest p → present god p)
    (universal : ∀ p, manifest p)
    (immense : ¬ measured god)
    (measure : ∀ a, finitelyBounded a → measured a)
    : (present god here ∧ present god there) ∧ ¬ (∀ p q, present god p → p ≠ q → ¬ present god q) ∧ ¬ finitelyBounded god := by
  have h := Lombard.hilarys_contrast_of_bodily_and_divine_presence_excludes_bodily_circumscription_at_a_place here there body god present manifest apart bodyHere confined throughOwn universal
  exact ⟨h.2.1,h.2.2.2,fun bounded => immense (measure _ bounded)⟩

/-- ST I. 25.2, co. Where a bound on the first agent would have to come from. -/
theorem any_finite_bound_on_active_power_would_require_a_recipient_limiting_the_agents_act
    (Person Kind : Type)
    (god : Person)
    (receives : Person → Person → Prop)
    (limited : Person → Prop)
    (boundsPower boundsAct : Kind → Prop)
    (reception : ∀ s, limited s → (∃ r, receives r s))
    (subsistence : ∀ r, ¬ receives r god)
    (correspondence : ∀ n, boundsPower n → boundsAct n)
    (restricted : ∀ n, boundsAct n → limited god)
    : ¬ limited god ∧ ¬ (∃ n, boundsPower n) := by
  have free := subsisting_act_is_unbounded Person god receives limited reception subsistence
  have bound := unlimited_act_excludes_a_bound_on_power Kind boundsPower boundsAct correspondence (fun n h => free (restricted n h))
  exact ⟨free,bound⟩

/-- ST I. 25.2, ad 1 Indetermination of matter and unrestricted act. -/
theorem a_form_unlimited_by_reception_can_be_complete_although_a_material_quantity_is_open_to_further_determination
    (Kind : Type)
    (material divine : Kind)
    (undetermined unrestricted incomplete : Kind → Prop)
    (materialCase : undetermined material)
    (receptivity : ∀ x, undetermined x → incomplete x)
    (divineCase : unrestricted divine ∧ ¬ incomplete divine)
    : incomplete material ∧ ¬ (∀ x, (undetermined x ∨ unrestricted x) → incomplete x) := ⟨receptivity _ materialCase,fun r => divineCase.2 (r _ (Or.inr divineCase.1))⟩

/-- ST I. 25.2, ad 2 An agent whose effect does not exhaust its power. -/
theorem no_one_finite_measure_exhausts_a_power_which_can_exceed_every_assigned_finite_measure
    (attainable : Nat → Prop)
    (further : ∀ n, attainable (n + 1))
    : (∀ n, ∃ m, attainable m ∧ n < m) ∧ ¬ (∃ n, ∀ m, attainable m → m ≤ n) := by
  constructor
  · exact fun n => ⟨n+1,further n,Nat.lt_succ_self n⟩
  · rintro ⟨n, ceiling⟩
    have h := ceiling (n+1) (further n)
    omega

/-- ST I. 25.2, ad 2 The direction of the final relation. -/
theorem failure_to_produce_an_effect_is_frustration_only_for_a_power_ordered_to_that_effect_as_its_end
    (Kind : Type)
    (god creature : Kind)
    (endOf : Kind → Kind → Prop)
    (frustrated : Kind → Prop)
    (attained : Kind → Kind → Prop)
    (orientation : endOf creature god)
    (independent : ∀ e, ¬ endOf god e)
    (failure : ∀ p, frustrated p → (∃ e, endOf p e ∧ ¬ attained p e))
    : endOf creature god ∧ ¬ frustrated god := by
  refine ⟨orientation,?_⟩
  intro h
  obtain ⟨e,t,_⟩ := failure _ h
  exact independent _ t

/-- ST I. 25.2, ad 3 Infinite duration and finite duration of a motion. -/
theorem a_temporal_effect_restricts_the_bodily_rule_without_making_an_incorporeal_mover_finite
    (Person Kind : Type)
    (god : Person)
    (motion : Kind)
    (bodily infinite : Person → Prop)
    (moves : Person → Kind → Prop)
    (takesTime : Kind → Prop)
    (unlimited : infinite god)
    (willing : moves god motion ∧ takesTime motion)
    (restricted : ∀ a m, bodily a → infinite a → moves a m → ¬ takesTime m)
    : (∀ a, infinite a → moves a motion → takesTime motion → ¬ bodily a) ∧ ¬ (∀ a m, infinite a → moves a m → ¬ takesTime m) := by
  exact ⟨fun a i m t body => restricted a motion body i m t,fun r => r _ _ unlimited willing.1 willing.2⟩

end Aquinas.Prima
