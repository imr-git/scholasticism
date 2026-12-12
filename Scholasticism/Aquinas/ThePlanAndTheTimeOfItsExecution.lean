import Scholasticism.Aquinas.TheEndBeyondNaturalCapacity

namespace Aquinas.Prima

/-- ST I. 23.2, arg. 1 The inference from action to passion. -/
theorem if_every_action_transferred_a_change_the_plan_itself_would_posit_a_reception
    (Person Kind : Type)
    (plan : Kind)
    (person : Person)
    (action : Kind → Prop)
    (reception : Kind → Person → Prop)
    (alters : Person → Prop)
    (act : action plan)
    (general : ∀ e, action e → reception e person)
    (change : ∀ e x, reception e x → alters x)
    : reception plan person ∧ alters person := ⟨general _ act,change _ _ (general _ act)⟩

/-- ST I. 23.2, arg. 2 What the two authorities must mean for the inference. -/
theorem the_objection_derives_a_present_subject_by_treating_both_instances_of_destination_as_actual_sending
    (Kind : Type)
    (recipient : Kind)
    (predestined intended sent existsNow : Kind → Prop)
    (decree : predestined recipient)
    (etymology : ∀ x, predestined x → intended x)
    (identityOfSenses : ∀ x, intended x → sent x)
    (actualMission : ∀ x, sent x → existsNow x)
    : sent recipient ∧ existsNow recipient := by
  have h := identityOfSenses _ (etymology _ decree)
  exact ⟨h,actualMission _ h⟩

/-- ST I. 23.2, arg. 2 Why Origen distinguishes the two Latin verbs. -/
theorem predication_of_sonship_before_and_after_the_assumption_excludes_begun_sonship_despite_temporal_humanity
    (Kind : Type)
    (before now : Kind)
    (son human : Kind → Prop)
    (appointed begins : Prop)
    (eternal : ∀ t, son t)
    (change : begins → (∃ t, ¬ son t))
    (presentHuman : human now)
    (decree : appointed)
    (beforeHumanity : ¬ human before)
    : (son before ∧ ¬ human before) ∧ (son now ∧ human now) ∧ (appointed ∧ ¬ begins) := by
  have h := Lombard.predestination_of_a_temporal_human_state_does_not_make_the_eternal_sonship_begin now son human appointed begins eternal change presentHuman decree
  exact ⟨⟨eternal _,beforeHumanity⟩,⟨h.2.2,h.2.1⟩,h.1⟩

/-- ST I. 23.2, arg. 3 Preparing a recipient. -/
theorem preparation_entails_a_new_disposition_in_the_recipient_if_every_preparation_is_receptive
    (Person Kind : Type)
    (benefit : Kind)
    (person : Person)
    (prepared receptive : Kind → Prop)
    (disposes : Kind → Person → Prop)
    (gift : prepared benefit)
    (general : ∀ g, prepared g → receptive g)
    (change : ∀ g, receptive g → disposes g person)
    : disposes benefit person := change _ (general _ gift)

/-- ST I. 23.2, arg. 4 The time of the terms in a definition. -/
theorem putting_temporal_grace_inside_the_essence_of_a_decree_would_exclude_its_location_in_an_eternal_agent
    (Kind : Type)
    (grace decree : Kind)
    (temporal eternal inGod : Kind → Prop)
    (component : Kind → Kind → Prop)
    (timeOfGrace : temporal grace)
    (inclusion : component grace decree)
    (transfer : ∀ x y, temporal x → component x y → temporal y)
    (exclusion : ∀ x, temporal x → ¬ eternal x)
    (divine : ∀ x, inGod x → eternal x)
    : temporal decree ∧ ¬ inGod decree := by
  have t := transfer _ _ timeOfGrace inclusion
  exact ⟨t,fun h => exclusion _ t (divine _ h)⟩

/-- ST I. 23.2, s. c. Augustine’s full definition. -/
theorem the_foreknowledge_of_prepared_gifts_has_its_subject_in_the_knower_while_its_scope_is_narrower_than_foreknowledge
    (Person Kind : Type)
    (fault : Kind)
    (knower : Person)
    (future foreknown prepared good : Kind → Prop)
    (located : Kind → Person → Prop)
    (occurrence : future fault)
    (evil : ¬ good fault)
    (foresight : ∀ x, future x → foreknown x)
    (preparation : ∀ x, prepared x → good x)
    (presupposes : ∀ x, prepared x → foreknown x)
    (knowing : ∀ x, foreknown x → located x knower)
    : (∀ x, prepared x → located x knower) ∧ ¬ (∀ x, foreknown x → prepared x) := by
  have h := Lombard.foreknowledge_has_a_wider_range_than_the_preparation_of_grace fault future foreknown prepared good occurrence evil foresight preparation presupposes
  exact ⟨fun x hx => knowing x (h.1 x hx),h.2⟩

/-- ST I. 23.2, co. Plan, agent, and patient. -/
theorem a_plan_in_the_divine_intellect_can_be_executed_in_the_recipient_by_calling_and_glorifying
    (Person Kind : Type)
    (god recipient : Person)
    (planFor : Person → Kind)
    (belongs : Kind → Person → Prop)
    (predestined called justified glorified : Person → Prop)
    (decree : predestined recipient)
    (plan : ∀ x, predestined x → belongs (planFor x) god)
    (vocation : ∀ x, predestined x → called x)
    (justice : ∀ x, called x → justified x)
    (glory : ∀ x, justified x → glorified x)
    : belongs (planFor recipient) god ∧ called recipient ∧ justified recipient ∧ glorified recipient := by
  have h := the_plan_and_its_execution_in_the_recipient Person Kind god planFor belongs predestined called glorified plan vocation (fun x c _ => glory x (justice x c)) recipient decree
  exact ⟨h.1,h.2.1,justice _ h.2.1,h.2.2⟩

/-- ST I. 23.2, ad 1 Understanding and heating. -/
theorem an_immanent_plan_and_a_transitive_execution_falsify_a_uniform_rule_of_passive_change
    (Kind : Type)
    (plan execution : Kind)
    (act immanent transitive changesPatient : Kind → Prop)
    (design : act plan ∧ immanent plan)
    (action : transitive execution)
    (immanence : ∀ x, immanent x → ¬ changesPatient x)
    (passage : ∀ x, transitive x → changesPatient x)
    : changesPatient execution ∧ ¬ changesPatient plan ∧ ¬ (∀ x, act x → changesPatient x) := by
  have h := immanence _ design.2
  exact ⟨passage _ action,h,fun r => h (r _ design.1)⟩

/-- ST I. 23.2, ad 2 Eleazar resolves in advance. -/
theorem eleazars_present_resolution_can_have_a_future_action_as_its_object_before_that_action_exists
    (Kind : Type)
    (deed : Kind)
    (resolves doneNow existsNow sentNow : Kind → Prop)
    (resolve : resolves deed)
    (futureDeed : ¬ existsNow deed)
    (execution : ∀ x, sentNow x → existsNow x)
    (action : ∀ x, doneNow x → existsNow x)
    : (resolves deed ∧ ¬ doneNow deed) ∧ ¬ sentNow deed ∧ ¬ (∀ x, resolves x → existsNow x) := ⟨⟨resolve,fun h => futureDeed (action _ h)⟩,fun h => futureDeed (execution _ h),fun r => futureDeed (r _ resolve)⟩

/-- ST I. 23.2, ad 3 The two subjects of preparation. -/
theorem preparing_to_give_locates_the_plan_in_the_agent_even_before_a_patient_has_been_disposed
    (Person Kind : Type)
    (agent recipient : Person)
    (work : Kind)
    (conceived belongs : Kind → Person → Prop)
    (disposed : Person → Prop)
    (plan : conceived work agent)
    (intellect : ∀ w x, conceived w x → belongs w x)
    (earlier : ¬ disposed recipient)
    : belongs work agent ∧ ¬ (∀ w, belongs w agent → disposed recipient) := by
  have h := intellect _ _ plan
  exact ⟨h,fun r => earlier (r _ h)⟩

/-- ST I. 23.2, ad 4 Naming a cause through its effect. -/
theorem a_cause_related_to_a_temporal_effect_need_not_share_the_effects_time
    (Kind : Type)
    (plan grace : Kind)
    (eternal temporal : Kind → Prop)
    (orderedTo : Kind → Kind → Prop)
    (abiding : eternal plan)
    (gift : temporal grace)
    (relation : orderedTo plan grace)
    (exclusive : ∀ x, eternal x → ¬ temporal x)
    : ¬ temporal plan ∧ ¬ (∀ x y, orderedTo x y → temporal y → temporal x) := by
  have h := exclusive _ abiding
  exact ⟨h,fun r => h (r _ _ relation gift)⟩

end Aquinas.Prima
