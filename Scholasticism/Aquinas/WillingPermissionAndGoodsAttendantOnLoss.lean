import Scholasticism.Aquinas.ConditionalNecessityAndTheModeOfAnEffect

namespace Aquinas.Prima

/-- ST I. 19.9, arg. 1 Augustine on the permission of evil. -/
theorem calling_the_occurrence_of_a_fault_good_supplies_the_objection_with_a_willed_object_only_under_that_description
    (Kind : Type)
    (fault occurrence : Kind)
    (good willed : Kind → Prop)
    (valuation : good occurrence)
    (universal : ∀ x, good x → willed x)
    (transfer : willed occurrence → willed fault)
    : willed fault := transfer (universal _ valuation)

/-- ST I. 19.9, arg. 2 Beauty by comparison. -/
theorem the_objection_from_the_beauty_of_the_whole_needs_a_rule_transferring_a_willed_order_to_each_associated_fault
    (Kind : Type)
    (fault orderOfWhole : Kind)
    (contributesTo : Kind → Kind → Prop)
    (willed : Kind → Prop)
    (comparison : contributesTo fault orderOfWhole)
    (endRule : willed orderOfWhole)
    (transfer : ∀ x y, contributesTo x y → willed y → willed x)
    : willed fault := transfer _ _ comparison endRule

/-- ST I. 19.9, arg. 3 An omitted middle in the argument from opposites. -/
theorem an_actual_fault_rules_out_effective_prevention_but_yields_positive_willing_only_with_the_missing_disjunction
    (Kind : Type)
    (fault : Kind)
    (occurs willsOccurrence willsAbsence : Kind → Prop)
    (actual : occurs fault)
    (efficacy : ∀ x, willsAbsence x → ¬ occurs x)
    : ¬ willsAbsence fault ∧ ((willsOccurrence fault ∨ willsAbsence fault) ↔ willsOccurrence fault) := Lombard.the_first_schools_inference_to_willing_an_actual_evil_requires_an_exhaustive_disjunction_of_volitions fault occurs willsOccurrence willsAbsence actual efficacy

/-- ST I. 19.9, s. c. Augustine on making someone worse. -/
theorem augustines_comparison_with_a_wise_agent_excludes_willing_a_persons_fault_as_its_author
    (Person Kind : Type)
    (wise god : Person)
    (fall : Kind)
    (causes willsAsAuthor : Person → Kind → Prop)
    (wisdom : ¬ causes wise fall)
    (comparison : causes god fall → causes wise fall)
    (authorship : ∀ p e, willsAsAuthor p e ↔ causes p e)
    : ¬ causes god fall ∧ ¬ willsAsAuthor god fall := Lombard.the_argument_from_the_wise_person_excludes_divine_authorship_of_a_persons_moral_deterioration wise god fall causes willsAsAuthor wisdom comparison authorship

/-- ST I. 19.9, co. Three cases of incidental loss. -/
theorem the_natural_agent_the_lion_and_the_wrongdoer_seek_goods_under_descriptions_that_can_carry_a_loss
    (Kind : Type)
    (evilAsSuch goodAspect chosen : Kind → Prop)
    (accompanies : Kind → Kind → Prop)
    (appetite : ∀ x, chosen x → goodAspect x)
    (privation : ∀ x, evilAsSuch x → ¬ goodAspect x)
    (consequence : ∃ g l, chosen g ∧ accompanies l g)
    : (∀ x, evilAsSuch x → ¬ chosen x) ∧ (∃ g l, goodAspect g ∧ accompanies l g) := evil_as_such_and_an_accompanying_loss Kind evilAsSuch goodAspect chosen accompanies appetite privation consequence

/-- ST I. 19.9, co. The direction of preference. -/
theorem a_fault_deviating_from_the_supreme_good_cannot_be_willed_even_incidentally_on_the_preference_principle
    (Kind : Type)
    (divineGood fault : Kind)
    (preferred : Kind → Kind → Prop)
    (incidentallyChosen : Kind → Prop)
    (requirement : incidentallyChosen fault → (∃ other, preferred other divineGood))
    (supreme : ∀ x, ¬ preferred x divineGood)
    : ¬ incidentallyChosen fault := by
  intro h
  obtain ⟨x,p⟩ := requirement h
  exact supreme _ p

/-- ST I. 19.9, co. Penal and natural losses. -/
theorem justice_and_the_continuation_of_natural_order_can_be_willed_with_attendant_penalty_or_corruption
    (Kind : Type)
    (justice natureOrder penalty corruption : Kind)
    (intended : Kind → Prop)
    (attachedTo acceptedFor : Kind → Kind → Prop)
    (ends : intended justice ∧ intended natureOrder)
    (connection : attachedTo penalty justice ∧ attachedTo corruption natureOrder)
    (accompaniment : ∀ x y, attachedTo x y → intended y → acceptedFor x y)
    : acceptedFor penalty justice ∧ acceptedFor corruption natureOrder := ⟨accompaniment _ _ connection.1 ends.1,accompaniment _ _ connection.2 ends.2⟩

/-- ST I. 19.9, ad 1 The persecutor and the martyr. -/
theorem the_patience_of_martyrs_can_be_a_good_fruit_of_persecution_without_conferring_goodness_on_the_persecution
    (Person Kind : Type)
    (persecution : Person)
    (patience : Kind)
    (occasions : Person → Kind → Prop)
    (goodFruit : Kind → Prop)
    (goodInItself : Person → Prop)
    (occasion : occasions persecution patience)
    (profit : goodFruit patience)
    (fault : ¬ goodInItself persecution)
    : (∃ fruit, occasions persecution fruit ∧ goodFruit fruit) ∧ ¬ goodInItself persecution := Lombard.a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself persecution patience occasions goodFruit goodInItself occasion profit fault

/-- ST I. 19.9, ad 2 Dionysius’s speaker and his answer. -/
theorem the_productive_good_in_a_process_of_generation_does_not_belong_to_evil_as_destructive
    (Kind : Type)
    (destructive formative : Kind)
    (generates destroys : Kind → Prop)
    (privation : destroys destructive ∧ ¬ generates destructive)
    (positive : generates formative)
    : destructive ≠ formative ∧ ¬ (∀ x, destroys x → generates x) := ⟨fun h => privation.2 (h ▸ positive),fun h => privation.2 (h _ privation.1)⟩

/-- ST I. 19.9, ad 3 The affirmative act of permission. -/
theorem permitting_a_fault_is_compatible_with_neither_willing_it_as_author_nor_willing_its_nonoccurrence
    (Kind : Type)
    (fault : Kind)
    (occurs willsOccurrence willsAbsence authors permits : Kind → Prop)
    (actual : occurs fault)
    (notAuthor : ¬ authors fault)
    (production : ∀ e, willsOccurrence e → authors e)
    (prevention : ∀ e, willsAbsence e → ¬ occurs e)
    (permission : permits fault)
    : (permits fault ∧ occurs fault) ∧ ¬ (willsOccurrence fault ∨ willsAbsence fault) := Lombard.the_counterposition_rejects_exhaustivity_without_leaving_either_of_the_positive_volitions_frustrated fault occurs willsOccurrence willsAbsence authors permits actual notAuthor production prevention permission

end Aquinas.Prima
