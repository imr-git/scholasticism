import Scholasticism.Aquinas.ReasonsForWorksAndCausesOfWilling

namespace Aquinas.Prima

/-- ST I. 19.6, arg. 1 A contested scope in First Timothy. -/
theorem individual_universal_willing_and_an_unsaved_person_would_refute_unrestricted_efficacy
    (Kind : Type)
    (saved salvationWilled : Kind → Prop)
    (individualReading : ∀ p, salvationWilled p)
    (loss : ∃ p, ¬ saved p)
    : ¬ (∀ p, salvationWilled p → saved p) := by
  obtain ⟨p,missing⟩ := loss
  exact fun h => missing (h _ (individualReading _))

/-- ST I. 19.6, arg. 2 An unrealized possible good. -/
theorem extending_the_range_of_knowledge_to_the_range_of_willing_would_include_an_unrealized_good
    (Kind : Type)
    (unmade : Kind)
    (possibleGood willed carriedOut : Kind → Prop)
    (possible : possibleGood unmade)
    (absence : ¬ carriedOut unmade)
    (transfer : ∀ x, possibleGood x → willed x)
    : ∃ x, willed x ∧ ¬ carriedOut x := ⟨unmade,transfer _ possible,absence⟩

/-- ST I. 19.6, arg. 3 A failure of the bodily instrument. -/
theorem an_impaired_leg_can_frustrate_an_immediate_motor_power_where_its_intended_motion_depends_on_that_leg
    (Kind : Type)
    (patient : Kind)
    (motivePower legAdequate walks : Kind → Prop)
    (power : motivePower patient)
    (impairment : ¬ legAdequate patient)
    (dependence : ∀ p, walks p → legAdequate p)
    : ¬ (∀ p, motivePower p → walks p) := fun h => impairment (dependence _ (h _ power))

/-- ST I. 19.6, s. c. What God has willed and done. -/
theorem the_psalms_universal_of_divine_action_reaches_any_work_unconditionally_willed
    (Kind : Type)
    (work : Kind)
    (willedAbsolutely carriedOut unfulfilled : Kind → Prop)
    (psalm : ∀ x, willedAbsolutely x → carriedOut x)
    (failure : ∀ x, unfulfilled x → ¬ carriedOut x)
    (will : willedAbsolutely work)
    : carriedOut work ∧ ¬ unfulfilled work := ⟨psalm _ will,fun h => failure _ h (psalm _ will)⟩

/-- ST I. 19.6, co. The analogy with a universal formal condition. -/
theorem a_particular_form_can_be_absent_from_an_existing_thing_whereas_being_cannot_be_absent_in_the_same_respect
    (Kind : Type)
    (stone : Kind)
    (existsAsThing being living : Kind → Prop)
    (instanceRule : existsAsThing stone ∧ ¬ living stone)
    (universal : ∀ x, existsAsThing x → being x)
    : (∃ x, being x ∧ ¬ living x) ∧ ¬ (∃ x, existsAsThing x ∧ ¬ being x) := by
  refine ⟨⟨stone,universal _ instanceRule.1,instanceRule.2⟩,?_⟩
  rintro ⟨x,h,absent⟩
  exact absent (universal _ h)

/-- ST I. 19.6, co. Why a particular failure can remain within a universal order. -/
theorem an_interfering_natural_cause_remains_within_a_universal_cause_that_includes_every_particular_cause
    (Person Kind : Type)
    (event : Person)
    (occurs withinOrder : Person → Prop)
    (particular withinUniversal : Kind → Prop)
    (produces : Kind → Person → Prop)
    (provenance : ∀ x, occurs x → (∃ c, particular c ∧ produces c x))
    (inclusion : ∀ c, particular c → withinUniversal c)
    (reach : ∀ c x, withinUniversal c → produces c x → withinOrder x)
    (actual : occurs event)
    : withinOrder event := interfering_causes_remain_within_universal_order Person Kind occurs particular withinUniversal produces withinOrder provenance inclusion reach event actual

/-- ST I. 19.6, co. Two orders in the example of the sinner. -/
theorem disobeying_a_precept_can_leave_the_disobedient_person_subject_to_the_order_of_justice
    (Kind : Type)
    (wrongdoer : Kind)
    (disobeys underJustice actsAsCommanded : Kind → Prop)
    (fault : disobeys wrongdoer)
    (consequence : ∀ p, disobeys p → underJustice p)
    (precept : ∀ p, disobeys p → ¬ actsAsCommanded p)
    : underJustice wrongdoer ∧ ¬ actsAsCommanded wrongdoer := ⟨consequence _ fault,precept _ fault⟩

/-- ST I. 19.6, ad 1 First reading, the source of every salvation. -/
theorem lombards_augustinian_restriction_to_those_saved_preserves_the_dependency_of_every_salvation
    (Kind : Type)
    (unsaved : Kind)
    (saved willed : Kind → Prop)
    (dependency : ∀ p, saved p → willed p)
    (efficacy : ∀ p, willed p → saved p)
    (missing : ¬ saved unsaved)
    : (∀ p, saved p → willed p) ∧ ¬ (∀ p, willed p) := Lombard.every_salvation_requires_the_divine_will_without_every_person_being_saved unsaved saved willed dependency efficacy missing

/-- ST I. 19.6, ad 1 Second reading, persons from every condition. -/
theorem representation_of_each_human_condition_does_not_require_the_salvation_of_every_individual_in_that_condition
    (Person Kind : Type)
    (unsaved : Person)
    (category : Person → Kind)
    (saved : Person → Prop)
    (representation : ∀ k, ∃ p, category p = k ∧ saved p)
    (loss : ¬ saved unsaved)
    : (∃ p, category p = category unsaved ∧ saved p) ∧ ¬ (∀ p, saved p) := ⟨representation _,fun h => loss (h _)⟩

/-- ST I. 19.6, ad 1 Third reading, antecedent and consequent willing. -/
theorem consideration_of_an_individual_as_human_differs_from_considering_the_same_person_with_all_particular_circumstances
    (Kind : Type)
    (humanConsideration fullCircumstances : Kind)
    (lifeFavored sentenceWilled : Kind → Prop)
    (human : lifeFavored humanConsideration)
    (judgmentCase : sentenceWilled fullCircumstances)
    (incompatible : ∀ k, sentenceWilled k → ¬ lifeFavored k)
    : humanConsideration ≠ fullCircumstances ∧ ¬ lifeFavored fullCircumstances := ⟨fun h => incompatible _ judgmentCase (h ▸ human),incompatible _ judgmentCase⟩

/-- ST I. 19.6, ad 2 Knowledge in the knower, appetite for things in themselves. -/
theorem knowledge_of_every_possible_good_leaves_room_for_a_good_that_is_not_willed_to_exist_in_created_nature
    (Kind : Type)
    (alternative : Kind)
    (exemplarKnown willedInNature produced : Kind → Prop)
    (intellect : ∀ w, exemplarKnown w)
    (efficacy : ∀ w, willedInNature w → produced w)
    (omitted : ¬ produced alternative)
    : (∀ w, exemplarKnown w) ∧ ¬ (∀ w, willedInNature w) := by
  have h := the_exemplar_can_be_present_to_knowledge_in_every_order_while_a_corresponding_product_is_absent_in_one Kind alternative exemplarKnown willedInNature produced intellect efficacy omitted
  exact ⟨h.1,h.2.1⟩

/-- ST I. 19.6, ad 3 The scope of the first cause. -/
theorem a_defective_instrument_cannot_place_its_actual_consequence_outside_every_cause_in_an_inclusive_order
    (Kind : Type)
    (obstacle outcome : Kind)
    (inOrder : Kind → Prop)
    (produces : Kind → Kind → Prop)
    (included : inOrder obstacle)
    (defectEffect : produces obstacle outcome)
    (closure : ∀ x y, inOrder x → produces x y → inOrder y)
    : inOrder obstacle ∧ inOrder outcome := ⟨included,closure _ _ included defectEffect⟩

end Aquinas.Prima
