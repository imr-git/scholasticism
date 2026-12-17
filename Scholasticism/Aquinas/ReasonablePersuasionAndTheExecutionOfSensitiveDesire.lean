import Scholasticism.Aquinas.PleasureAvoidanceAndResistanceToAnObstacle

namespace Aquinas.Prima

/-- ST I. 81.3, arg. 1 What follows from the serpent comparison. -/
theorem a_sensitive_impulse_can_arise_without_deliberation_while_later_deliberation_changes_its_intensity
    (Kind : Type)
    (initial later : Kind)
    (intensity : Kind → Nat)
    (considered : Kind → Prop)
    (unsolicited : ¬ considered initial)
    (reflection : considered later)
    (mitigation : intensity later < intensity initial)
    : initial ≠ later ∧ intensity later ≠ intensity initial ∧ ¬ (∀ t, ¬ considered t) := by
  exact ⟨fun e => unsolicited (e ▸ reflection),Nat.ne_of_lt mitigation,fun none => none _ reflection⟩

/-- ST I. 81.3, arg. 2 The opposing law in Romans 7. -/
theorem resistance_to_the_law_of_the_mind_can_take_place_without_consent_or_outward_execution
    (Person : Type)
    (resisted indulged : Person)
    (felt consented executed : Person → Prop)
    (episodes : felt resisted ∧ felt indulged)
    (refusal : ¬ consented resisted)
    (surrender : consented indulged ∧ executed indulged)
    (voluntary : ∀ x, executed x → consented x)
    : (felt resisted ∧ ¬ executed resisted) ∧ (felt indulged ∧ executed indulged) ∧ resisted ≠ indulged := by
  have h := sensitive_urge_alone_does_not_command_human_action Person resisted felt executed consented episodes.1 refusal voluntary
  exact ⟨h,⟨episodes.2,surrender.2⟩,fun e => refusal (e ▸ surrender.1)⟩

/-- ST I. 81.3, arg. 3 Hearing and seeing at will. -/
theorem an_external_sense_cannot_be_exercised_at_will_when_its_object_is_absent
    (Kind : Type)
    (now : Kind)
    (willsHearing sound hears : Kind → Prop)
    (attempt : willsHearing now)
    (silence : ¬ sound now)
    (external : ∀ t, hears t → sound t)
    : (willsHearing now ∧ ¬ hears now) ∧ ¬ (∀ t, willsHearing t → hears t) := by
  have n : ¬ hears now := fun h => silence (external _ h)
  exact ⟨⟨attempt,n⟩,fun all => n (all _ attempt)⟩

/-- ST I. 81.3, s. c. The sense of persuasion in John of Damascus. -/
theorem the_fact_that_desire_and_anger_admit_persuasion_does_not_entail_that_every_instance_has_been_persuaded
    (Person Kind : Type)
    (desire anger : Person)
    (disciplined unruly : Kind)
    (openTo persuaded : Person → Kind → Prop)
    (caseOne : openTo anger disciplined ∧ persuaded anger disciplined)
    (caseTwo : openTo desire unruly ∧ ¬ persuaded desire unruly)
    : (∃ x t, openTo x t ∧ persuaded x t) ∧ ¬ (∀ x t, openTo x t → persuaded x t) := by
  exact ⟨⟨_,_,caseOne⟩,fun all => caseTwo.2 (all _ _ caseTwo.1)⟩

/-- ST I. 81.3, co. How reason acts on appetite itself. -/
theorem a_general_consideration_can_change_fear_through_a_revised_particular_estimate
    (Person Kind : Type)
    (agent : Person)
    (encounter : Kind)
    (sheltered safer : Kind → Prop)
    (recognizes : Person → Kind → Prop)
    (fearBefore fearAfter : Nat)
    (general : ∀ k, sheltered k → safer k)
    (caseKnown : sheltered encounter ∧ recognizes agent encounter)
    (moderation : ∀ k, safer k → recognizes agent k → fearAfter < fearBefore)
    : safer encounter ∧ fearAfter < fearBefore := by
  have particular := general _ caseKnown.1
  exact ⟨particular,moderation _ particular caseKnown.2⟩

/-- ST I. 81.3, co. Judging this person and this act. -/
theorem particular_application_explains_why_regulating_an_impulse_is_attributed_to_reason_in_its_discursive_office
    (Person Kind : Type)
    (agent : Person)
    (deed : Kind)
    (hasRole : Person → Prop)
    (appropriate : Kind → Prop)
    (directs enactedVia : Person → Kind → Prop)
    (rule : ∀ p k, hasRole p → appropriate k → directs p k)
    (recognition : hasRole agent ∧ appropriate deed)
    (follows : ∀ p k, directs p k → enactedVia p k)
    : (directs agent deed ∧ enactedVia agent deed) ∧ (∃ k, appropriate k ∧ directs agent k) := by
  have h := a_universal_practical_rule_reaches_this_occasion_only_through_the_judgment_that_it_falls_under_the_rule Person Kind agent deed hasRole appropriate directs enactedVia rule recognition follows
  exact ⟨h,⟨_,recognition.2,h.1⟩⟩

/-- ST I. 81.3, co. What the will controls directly. -/
theorem an_impulse_that_moves_the_sheep_to_flight_can_be_felt_in_a_human_without_the_willed_execution_of_that_flight
    (Person : Type)
    (sheep human : Person)
    (felt flees consented : Person → Prop)
    (sheepCase : felt sheep ∧ flees sheep)
    (humanCase : felt human ∧ ¬ consented human)
    (condition : flees human → consented human)
    : (felt sheep ∧ flees sheep) ∧ (felt human ∧ ¬ flees human) ∧ ¬ (∀ a, felt a → flees a) := by
  have stays : ¬ flees human := fun h => humanCase.2 (condition h)
  exact ⟨sheepCase,⟨humanCase.1,stays⟩,fun all => stays (all _ humanCase.1)⟩

/-- ST I. 81.3, ad 1 A power considered by its source and by its acts. -/
theorem an_act_can_belong_to_a_sensitive_power_while_its_occurrence_is_partly_explained_by_reason
    (Kind : Type)
    (courageousResponse : Kind)
    (sensitive reasonPrompts : Kind → Prop)
    (source : sensitive courageousResponse)
    (preparation : reasonPrompts courageousResponse)
    : (∃ x, sensitive x ∧ reasonPrompts x) ∧ ¬ (∀ x, sensitive x → ¬ reasonPrompts x) := by
  exact ⟨⟨_,source,preparation⟩,fun all => all _ source preparation⟩

/-- ST I. 81.3, ad 2 Political rule and despotic rule. -/
theorem a_power_can_follow_a_command_on_one_occasion_and_resist_it_on_another_because_it_has_an_additional_principle_of_motion
    (Kind : Type)
    (compliant resistant : Kind)
    (counsel follows imagePulls : Kind → Prop)
    (obedience : counsel compliant ∧ follows compliant)
    (struggle : counsel resistant ∧ imagePulls resistant ∧ ¬ follows resistant)
    : (∃ k, counsel k ∧ follows k) ∧ (∃ k, counsel k ∧ imagePulls k ∧ ¬ follows k) ∧ compliant ≠ resistant := by
  exact ⟨⟨_,obedience⟩,⟨_,struggle⟩,fun e => struggle.2.2 (e ▸ obedience.2)⟩

/-- ST I. 81.3, ad 3 The scope of power over an image. -/
theorem forming_an_internal_image_in_the_absence_of_a_sensible_object_does_not_amount_to_presently_perceiving_it
    (Kind : Type)
    (tree : Kind)
    (image present sees : Kind → Prop)
    (picture : image tree)
    (absence : ¬ present tree)
    (external : ∀ k, sees k → present k)
    : (image tree ∧ ¬ sees tree) ∧ ¬ (∀ k, image k → sees k) := by
  have n : ¬ sees tree := fun h => absence (external _ h)
  exact ⟨⟨picture,n⟩,fun all => n (all _ picture)⟩

end Aquinas.Prima
