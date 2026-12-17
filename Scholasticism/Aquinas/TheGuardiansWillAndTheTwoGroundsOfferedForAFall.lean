import Scholasticism.Aquinas.ForceConsentAndFear
import Scholasticism.Aquinas.ThePermittedTrialAndTheGuardiansContinuingCharge

namespace Aquinas.Prima

/-- ST I. 113.7, arg. 1 Two conditions on an inference from tears. -/
theorem the_weeping_of_isaiahs_messengers_proves_sorrow_in_a_guardian_only_if_the_speaker_is_identified_and_the_affect_is_literal
    (Agent : Type)
    (envoy guard : Agent)
    (weeps sad blessed : Agent → Prop)
    (tears : weeps envoy)
    (sign : ∀ x, weeps x → sad x)
    (status : ¬ blessed envoy ∧ blessed guard)
    (beatitude : ∀ x, blessed x → ¬ sad x)
    : (sad envoy ∧ ¬ sad guard ∧ envoy ≠ guard) ∧ ¬ (∀ x y, weeps x → blessed y → sad y) := by
  have n := beatitude _ status.2
  exact ⟨⟨sign _ tears,n,fun e => status.1 (e ▸ status.2)⟩,fun rule => n (rule _ _ tears status.2)⟩

/-- ST I. 113.7, arg. 2 What Augustine’s account requires. -/
theorem the_loss_of_a_ward_entails_sorrow_only_if_the_loss_opposes_the_will_under_the_respect_that_governs_the_actual_case
    (Event : Type)
    (loss : Event)
    (desiredInItself approvedInContext sad : Event → Prop)
    (wish : ¬ desiredInItself loss)
    (order : approvedInContext loss)
    (condition : ∀ e, sad e → ¬ approvedInContext e)
    : (¬ desiredInItself loss ∧ ¬ sad loss) ∧ ¬ (∀ e, ¬ desiredInItself e → sad e) := by
  have n := fun s => condition _ s order
  exact ⟨⟨wish,n⟩,fun law => n (law _ wish)⟩

/-- ST I. 113.7, arg. 3 Two kinds of contrary. -/
theorem joy_over_repentance_supports_grief_at_a_fall_only_under_a_rule_transferring_the_opposition_of_events_to_affects
    (Event : Type)
    (change fall : Event)
    (opposite : Event → Event → Prop)
    (joy grief : Event → Prop)
    (cases : opposite change fall ∧ joy change)
    (retained : joy fall)
    (exclusive : ∀ e, joy e → ¬ grief e)
    : (opposite change fall ∧ joy change ∧ ¬ grief fall) ∧ ¬ (∀ x y, opposite x y → joy x → grief y) := by
  have n := exclusive _ retained
  exact ⟨⟨cases.1,cases.2,n⟩,fun transfer => n (transfer _ _ cases.1 cases.2)⟩

/-- ST I. 113.7, arg. 4 Origen’s two subjects of the inquiry. -/
theorem a_judgment_that_tests_ministerial_neglect_against_human_sloth_does_not_yet_find_the_guardian_guilty
    (Case : Type)
    (lapse : Case)
    (investigated ministerFailed humanIdle : Case → Prop)
    (inquiry : investigated lapse)
    (alternatives : ∀ e, investigated e → ministerFailed e ∨ humanIdle e)
    (testimony : ¬ ministerFailed lapse)
    : (investigated lapse ∧ humanIdle lapse) ∧ ¬ (∀ e, investigated e → ministerFailed e) := by
  have cause := (alternatives _ inquiry).resolve_left testimony
  exact ⟨⟨inquiry,cause⟩,fun verdict => testimony (verdict _ inquiry)⟩

/-- ST I. 113.7, arg. 4 What the two Latin readings imply. -/
theorem the_reading_ignorance_requires_a_further_premise_to_establish_the_human_sloth_named_in_the_reply
    (Case : Type)
    (excused negligent : Case)
    (ignorant idle : Case → Prop)
    (innocentError : ignorant excused ∧ ¬ idle excused)
    (fault : ignorant negligent ∧ idle negligent)
    : (ignorant excused ∧ ignorant negligent ∧ excused ≠ negligent) ∧ ¬ (∀ c, ignorant c → idle c) := by
  exact ⟨⟨innocentError.1,fault.1,fun eq => innocentError.2 (eq ▸ fault.2)⟩,fun rule => innocentError.2 (rule _ innocentError.1)⟩

/-- ST I. 113.7, s. c. Applying the promise in Revelation. -/
theorem the_promised_absence_of_mourning_applies_to_a_guardian_if_the_guardian_already_possesses_that_completed_beatitude
    (Agent : Type)
    (guard : Agent)
    (blessed guardianInGlory grieves : Agent → Prop)
    (minister : guardianInGlory guard)
    (attained : ∀ a, guardianInGlory a → blessed a)
    (promise : ∀ a, blessed a → ¬ grieves a)
    : (blessed guard ∧ ¬ grieves guard) ∧ ¬ (∃ a, guardianInGlory a ∧ grieves a) := by
  have all := fun a h => promise a (attained a h)
  exact ⟨⟨attained _ minister,all _ minister⟩,fun ⟨a,g,s⟩ => all a g s⟩

/-- ST I. 113.7, co. The concrete circumstances of choice. -/
theorem the_mariner_can_choose_the_loss_of_cargo_in_the_actual_storm_and_value_its_preservation_in_the_absence_of_that_peril
    (cargo wreck : Nat)
    (chooseLoss : Nat → Nat → Prop)
    (worth : 0 < cargo)
    (danger : cargo < wreck)
    (comparison : ∀ a b, chooseLoss a b ↔ a < b)
    : (chooseLoss cargo wreck ∧ ¬ chooseLoss cargo 0) ∧ ¬ (∀ other, chooseLoss cargo other) := by
  have h := Aquinas.ForceConsentAndFear.the_order_between_preserving_life_and_preserving_cargo_reverses_the_comparison_in_a_storm cargo wreck worth danger
  have calm := fun c => h.2.2 ((comparison _ _).1 c)
  exact ⟨⟨(comparison _ _).2 h.1.1,calm⟩,fun rule => calm (rule 0)⟩

/-- ST I. 113.7, co. Assenting to a permission. -/
theorem the_guardians_assent_to_a_just_permission_excludes_sorrow_without_making_the_sin_an_object_of_desire_in_itself
    (Event : Type)
    (lapse : Event)
    (desiredInItself contrary grieves included permitted : Event → Prop)
    (fault : ¬ desiredInItself lapse)
    (allowed : permitted lapse)
    (order : ∀ e, permitted e → included e)
    (settled : ∀ e, included e → ¬ contrary e)
    (sorrow : ∀ e, grieves e → contrary e)
    : (¬ desiredInItself lapse ∧ permitted lapse ∧ ¬ grieves lapse) ∧ ¬ (∀ e, permitted e → desiredInItself e) := by
  have n := sorrow_would_require_an_event_contrary_to_the_guardians_settled_will Event lapse contrary grieves included (order _ allowed) settled sorrow
  exact ⟨⟨fault,allowed,n⟩,fun rule => fault (rule _ allowed)⟩

/-- ST I. 113.7, ad 1 Messengers, preachers and blessed angels. -/
theorem the_three_readings_of_isaiahs_messengers_assign_tears_to_different_bearers_or_in_different_senses
    (Agent : Type)
    (envoy preacher angel : Agent)
    (grieves cares : Agent → Prop)
    (literal allegorical figurative : Agent → Prop)
    (readings : literal envoy ∧ allegorical preacher ∧ figurative angel)
    (humanTears : grieves envoy ∧ grieves preacher)
    (celestial : cares angel ∧ ¬ grieves angel)
    : (literal envoy ∧ allegorical preacher ∧ figurative angel ∧ cares angel) ∧ envoy ≠ angel ∧ preacher ≠ angel := by
  exact ⟨⟨readings.1,readings.2.1,readings.2.2,celestial.1⟩,fun eq => celestial.2 (eq ▸ humanTears.1),fun eq => celestial.2 (eq ▸ humanTears.2)⟩

/-- ST I. 113.7, ad 2 Applying the answer to the second objection. -/
theorem opposition_to_a_general_wish_cannot_by_itself_establish_opposition_to_the_settled_will
    (Event : Type)
    (loss : Event)
    (againstWish settledConflict permitted : Event → Prop)
    (lossOfWard : againstWish loss)
    (actual : permitted loss)
    (alignment : ∀ e, permitted e → ¬ settledConflict e)
    : (againstWish loss ∧ ¬ settledConflict loss) ∧ ¬ (∀ e, againstWish e → settledConflict e) := by
  have n := alignment _ actual
  exact ⟨⟨lossOfWard,n⟩,fun law => n (law _ lossOfWard)⟩

/-- ST I. 113.7, ad 3 One ground of joy. -/
theorem joy_at_the_order_observed_in_both_cases_does_not_assign_the_same_moral_quality_to_repentance_and_sin
    (Event : Type)
    (repentance sin : Event)
    (intrinsicallyGood ordered joyAtOrder : Event → Prop)
    (opposition : intrinsicallyGood repentance ∧ ¬ intrinsicallyGood sin)
    (providence : ordered repentance ∧ ordered sin)
    (joy : ∀ e, ordered e → joyAtOrder e)
    : (joyAtOrder repentance ∧ joyAtOrder sin ∧ repentance ≠ sin) ∧ ¬ (∀ e, joyAtOrder e → intrinsicallyGood e) := by
  have s := joy _ providence.2
  exact ⟨⟨joy _ providence.1,s,fun eq => opposition.2 (eq ▸ opposition.1)⟩,fun law => opposition.2 (law _ s)⟩

/-- ST I. 113.7, ad 4 Witness and accused. -/
theorem the_guardians_appearance_as_witness_against_the_wards_sloth_does_not_make_the_guardian_the_accused
    (Agent Case : Type)
    (guard ward : Agent)
    (lapse : Case)
    (witness accused summoned : Agent → Case → Prop)
    (testimony : witness guard lapse)
    (charge : accused ward lapse)
    (procedure : ∀ a c, witness a c → summoned a c ∧ ¬ accused a c)
    : (summoned guard lapse ∧ accused ward lapse ∧ guard ≠ ward) ∧ ¬ (∀ a c, summoned a c → accused a c) := by
  have h := procedure _ _ testimony
  exact ⟨⟨h.1,charge,fun eq => h.2 (eq ▸ charge)⟩,fun inference => h.2 (inference _ _ h.1)⟩

end Aquinas.Prima
