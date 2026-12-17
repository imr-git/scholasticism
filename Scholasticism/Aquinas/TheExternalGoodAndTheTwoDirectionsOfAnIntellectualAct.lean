import Scholasticism.Aquinas.NaturalInclinationSensibleAppetiteAndTheWill

namespace Aquinas.Prima

/-- ST I. 59.2, arg. 1 Does every inclination reduce to one of two forms?. -/
theorem the_two_forms_offered_as_causes_of_inclination_do_not_identify_the_power_of_inclination_without_an_exhaustive_identity_rule
    (Kind : Type)
    (nature species will : Kind)
    (reachesExternalAsAppetite : Kind → Prop)
    (act : reachesExternalAsAppetite will)
    (distinction : ¬ reachesExternalAsAppetite nature ∧ ¬ reachesExternalAsAppetite species)
    : ¬ (will = nature ∨ will = species) := by
  intro options
  exact options.elim (fun e => distinction.1 (e ▸ act)) (fun e => distinction.2 (e ▸ act))

/-- ST I. 59.2, arg. 2 A proposed criterion for identity. -/
theorem coextension_of_the_good_and_the_true_identifies_the_powers_only_if_their_material_ranges_determine_the_powers
    (Person Kind : Type)
    (understanding will : Person)
    (good trueOf : Kind → Prop)
    (rangesOver : Person → Kind → Prop)
    (conversion : ∀ x, good x ↔ trueOf x)
    (intellect : ∀ x, rangesOver understanding x ↔ trueOf x)
    (appetite : ∀ x, rangesOver will x ↔ good x)
    (criterion : ∀ f g, (∀ x, rangesOver f x ↔ rangesOver g x) → f = g)
    : understanding = will := by
  apply criterion
  intro x
  exact (intellect x).trans ((conversion x).symm.trans (appetite x).symm)

/-- ST I. 59.2, arg. 3 Color and white. -/
theorem the_fact_that_white_is_a_color_preserves_its_visibility_but_does_not_supply_a_general_identity_criterion_for_faculties
    (Kind : Type)
    (white truth : Kind)
    (color visible good intelligible : Kind → Prop)
    (colorCase : color white)
    (sight : ∀ x, color x → visible x)
    (truthCase : intelligible truth ∧ good truth)
    : visible white ∧ (∃ x, intelligible x ∧ good x) := by
  exact ⟨sight _ colorCase,truth,truthCase⟩

/-- ST I. 59.2, s. c. Knowing evil as evil. -/
theorem the_intellects_apprehension_of_an_evil_as_evil_separates_its_object_from_the_object_of_will_in_that_same_respect
    (Person Kind : Type)
    (intellect will : Person)
    (evil : Kind)
    (operatesOn : Person → Kind → Prop)
    (underGood : Kind → Prop)
    (knowledge : operatesOn intellect evil)
    (appetite : ∀ x, operatesOn will x → underGood x)
    (asEvil : ¬ underGood evil)
    : intellect ≠ will ∧ ¬ (∀ x, operatesOn intellect x → operatesOn will x) := by
  have n := fun h => asEvil (appetite _ h)
  exact ⟨fun e => n (e ▸ knowledge),fun all => n (all _ knowledge)⟩

/-- ST I. 59.2, co. The limit of a created essence. -/
theorem a_created_will_that_reaches_an_infinite_good_outside_its_nature_cannot_be_identified_with_that_nature_under_the_containment_criterion
    (Person Kind : Type)
    (nature will : Person)
    (infiniteGood : Kind)
    (reaches contained : Person → Kind → Prop)
    (desire : reaches will infiniteGood)
    (creature : ¬ contained nature infiniteGood)
    (conditionOfIdentity : nature = will → (∀ g, reaches will g → contained nature g))
    : nature ≠ will ∧ (∃ g, reaches will g ∧ ¬ contained nature g) := by
  exact ⟨fun same => creature (conditionOfIdentity same _ desire),infiniteGood,desire,creature⟩

/-- ST I. 59.2, co. The object present in the knower and the knower tending toward the object. -/
theorem the_distinct_termini_of_reception_and_outward_inclination_distinguish_the_two_created_powers
    (Person Kind : Type)
    (intellect will : Person)
    (knower external endOfDesire endOfKnowledge : Kind)
    (goodAt trueAt : Kind → Prop)
    (direction : Person → Kind)
    (outward : endOfDesire = external)
    (inward : endOfKnowledge = knower)
    (ends : goodAt endOfDesire ∧ trueAt endOfKnowledge)
    (separation : knower ≠ external)
    (knowledge : direction intellect = endOfKnowledge)
    (appetite : direction will = endOfDesire)
    : intellect ≠ will ∧ (goodAt external ∧ trueAt knower) := by
  have k := a_desired_object_and_a_known_object_have_their_respective_termini_in_different_subjects Kind knower external endOfDesire endOfKnowledge goodAt trueAt outward inward ends separation
  have d := different_formal_directions_of_intellect_and_will Person Kind intellect will direction endOfKnowledge endOfDesire knowledge appetite k.2.2
  exact ⟨d,k.1,k.2.1⟩

/-- ST I. 59.2, co. The stated divine exception. -/
theorem divine_simplicity_and_the_containment_of_the_universal_good_remove_the_two_created_conditions_for_distinct_powers
    (Person Kind : Type)
    (intellect will nature : Person)
    (divineGood : Kind)
    (sought : Kind → Prop)
    (orderedTo : Kind → Kind → Prop)
    (simple : intellect = nature ∧ will = nature)
    (endRule : ∀ g, sought g → orderedTo g divineGood)
    : intellect = will ∧ ¬ (∃ g, sought g ∧ ¬ orderedTo g divineGood) := by
  refine ⟨simple.1.trans simple.2.symm,?_⟩
  rintro ⟨g,s,n⟩
  exact n (endRule _ s)

/-- ST I. 59.2, ad 1 Form and a further inclination. -/
theorem sustaining_its_own_existence_by_its_substantial_form_does_not_supply_the_further_principle_of_movement_toward_a_place
    (Person Kind : Type)
    (body : Person)
    (form weight : Kind)
    (sustains localPrinciple : Person → Kind)
    (being : sustains body = form)
    (inclination : localPrinciple body = weight)
    (distinction : form ≠ weight)
    : sustains body ≠ localPrinciple body ∧ ¬ (∀ b, sustains b = localPrinciple b) := by
  have d : sustains body ≠ localPrinciple body := fun e => distinction (being.symm.trans (e.trans inclination))
  exact ⟨d,fun all => d (all _)⟩

/-- ST I. 59.2, ad 2 Formal specification of a power. -/
theorem identity_of_the_underlying_object_is_compatible_with_different_powers_when_their_formal_accounts_differ
    (Person Kind : Type)
    (intellect will : Person)
    (materialObject formalAccount : Person → Kind)
    (truth good : Kind)
    (sameThing : materialObject intellect = materialObject will)
    (kinds : formalAccount intellect = truth ∧ formalAccount will = good)
    (different : truth ≠ good)
    : intellect ≠ will ∧ ¬ (∀ f g, materialObject f = materialObject g → f = g) := by
  have d := different_formal_directions_of_intellect_and_will Person Kind intellect will formalAccount truth good kinds.1 kinds.2 different
  exact ⟨d,fun all => d (all _ _ sameThing)⟩

/-- ST I. 59.2, ad 3 The two cross-predications. -/
theorem the_good_can_be_understood_as_true_and_truth_can_be_desired_as_good_without_reversing_the_formal_accounts_of_the_two_powers
    (Kind : Type)
    (desirableTruth understoodGood : Kind)
    (trueOf good availableToIntellect availableToWill : Kind → Prop)
    (convert : ∀ x, good x ↔ trueOf x)
    (cases : trueOf desirableTruth ∧ good understoodGood)
    (knowledge : ∀ x, trueOf x → availableToIntellect x)
    (desire : ∀ x, good x → availableToWill x)
    : availableToIntellect understoodGood ∧ availableToWill desirableTruth := by
  exact ⟨knowledge _ ((convert _).mp cases.2),desire _ ((convert _).mpr cases.1)⟩

end Aquinas.Prima
