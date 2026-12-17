import Scholasticism.Lombard.FirstEvilAndPrivationArguments
import Scholasticism.Aquinas.ActualDefectsAndTheOrderThatPermitsThem

namespace Aquinas.Prima

/-- ST I. 48.3, arg. 1 How to read not in existing things. -/
theorem excluding_a_defect_from_every_existing_bearer_would_exclude_its_inhering_in_any_good_bearer
    (Person Kind : Type)
    (defect : Kind)
    (good existing : Person → Prop)
    (inSubject : Kind → Person → Prop)
    (convert : ∀ p, good p → existing p)
    (reading : ∀ p, existing p → ¬ inSubject defect p)
    : ¬ (∃ p, good p ∧ inSubject defect p) := fun ⟨p,g,h⟩ => reading p (convert p g) h

/-- ST I. 48.3, arg. 2 Does nonbeing require a bearer. -/
theorem what_is_not_a_positive_being_can_still_require_an_existing_subject_if_it_is_a_privation
    (Kind : Type)
    (blindness : Kind)
    (positive needsSubject : Kind → Prop)
    (lack : ¬ positive blindness)
    (bearer : needsSubject blindness)
    : ¬ (∀ x, ¬ positive x → ¬ needsSubject x) ∧ (∃ x, needsSubject x ∧ ¬ positive x) := ⟨fun all => all _ lack bearer,⟨blindness,bearer,lack⟩⟩

/-- ST I. 48.3, arg. 3 Does one contrary have to be the subject of the other. -/
theorem one_contrary_cannot_bear_its_opposite_while_a_third_subject_can_bear_the_loss_of_either
    (Kind : Type)
    (animal sight : Kind)
    (bearsLoss : Kind → Prop)
    (subject : bearsLoss animal)
    (opposite : ¬ bearsLoss sight)
    : animal ≠ sight ∧ ¬ (∀ x, bearsLoss x → x = sight) := by
  have d : animal ≠ sight := fun e => opposite (e ▸ subject)
  exact ⟨d,fun h => d (h _ subject)⟩

/-- ST I. 48.3, arg. 4 The warning in Isaiah. -/
theorem a_reversal_of_moral_names_requires_opposite_predications_under_the_same_respect
    (Kind : Type)
    (nature act : Kind)
    (praised blamed : Kind → Prop)
    (judgments : praised nature ∧ blamed act)
    (honest : ¬ blamed nature)
    : (praised nature ∧ blamed act) ∧ nature ≠ act := by
  exact ⟨judgments,fun e => honest (e.symm ▸ judgments.2)⟩

/-- ST I. 48.3, s. c. Augustine and Lombard on the wicked human being. -/
theorem the_wicked_person_supplies_a_case_in_which_the_fault_presupposes_the_good_nature_that_bears_it
    (Person : Type)
    (human : Person)
    (goodNature defective wicked : Person → Prop)
    (vice : wicked human)
    (corrupt : ∀ p, wicked p → defective p)
    (subject : ∀ p, defective p → goodNature p)
    : (∃ p, goodNature p ∧ defective p ∧ wicked p) ∧ ¬ (∀ p, wicked p → ¬ goodNature p) := by
  have grounded := Lombard.a_privative_fault_requires_the_good_nature_of_the_one_who_is_wicked human goodNature defective wicked vice corrupt subject
  exact ⟨⟨human,grounded.1.1,corrupt _ vice,grounded.1.2⟩,grounded.2⟩

/-- ST I. 48.3, co. The gazelle and the lion. -/
theorem the_missing_speed_of_a_gazelle_does_not_make_a_human_defective_in_that_respect
    (Person Kind : Type)
    (human : Person)
    (speed : Kind)
    (due has : Person → Kind → Prop)
    (defectiveInSpeed : Person → Prop)
    (absence : ¬ has human speed)
    (notDue : ¬ due human speed)
    (condition : ∀ p, defectiveInSpeed p → due p speed ∧ ¬ has p speed)
    : (¬ has human speed ∧ ¬ defectiveInSpeed human) ∧ ¬ (∀ p, ¬ has p speed → defectiveInSpeed p) := by
  have required : ∀ p, defectiveInSpeed p → ∃ g, (g = speed ∧ due p speed) ∧ ¬ has p g := by
    intro p h
    exact ⟨speed,⟨rfl,(condition p h).1⟩,(condition p h).2⟩
  have no := Lombard.corruption_requires_a_good_of_the_subject defectiveInSpeed (fun p g => g = speed ∧ due p speed) (fun p g => ¬ has p g) required human (fun _ h => notDue h.2)
  exact ⟨⟨absence,no⟩,fun all => no (all _ absence)⟩

/-- ST I. 48.3, co. Potency to the form that is absent. -/
theorem the_subject_that_can_receive_light_is_good_as_a_capacity_even_when_it_is_dark
    (Person Kind : Type)
    (body : Person)
    (light : Kind)
    (capable present : Person → Kind → Prop)
    (perfection : Kind → Prop)
    (goodCapacity : Person → Prop)
    (aptitude : capable body light)
    (dark : ¬ present body light)
    (endGood : perfection light)
    (order : ∀ p f, capable p f → perfection f → goodCapacity p)
    : (goodCapacity body ∧ ¬ present body light) ∧ ¬ (∀ p, goodCapacity p → present p light) := by
  have worth := order _ _ aptitude endGood
  exact ⟨⟨worth,dark⟩,fun h => dark (h _ worth)⟩

/-- ST I. 48.3, ad 1 Dionysius’s restricted exclusion. -/
theorem inhering_as_a_loss_does_not_make_that_loss_a_constituent_or_natural_property_of_the_bearer
    (Person Kind : Type)
    (body : Person)
    (defect : Kind)
    (attributed constituent naturalProperty : Kind → Person → Prop)
    (loss : attributed defect body)
    (externalToEssence : ¬ constituent defect body ∧ ¬ naturalProperty defect body)
    : attributed defect body ∧ ¬ (∀ f p, attributed f p → constituent f p ∨ naturalProperty f p) := ⟨loss,fun rule => (rule _ _ loss).elim externalToEssence.1 externalToEssence.2⟩

/-- ST I. 48.3, ad 2 Negation in a subject. -/
theorem privation_is_a_negation_with_an_existing_subject_and_a_due_attribute
    (Person : Type)
    (candidate : Person)
    (existsInWorld due sees blind : Person → Prop)
    (condition : ∀ p, blind p ↔ existsInWorld p ∧ due p ∧ ¬ sees p)
    (absent : ¬ existsInWorld candidate ∧ ¬ sees candidate)
    : (∀ p, blind p → existsInWorld p) ∧ ¬ (∀ p, ¬ sees p → blind p) := ⟨fun p h => ((condition p).mp h).1,fun rule => absent.1 (((condition _).mp (rule _ absent.2)).1)⟩

/-- ST I. 48.3, ad 3 The subject is the animal, not its sight. -/
theorem one_retained_good_and_the_privative_loss_of_another_do_not_combine_opposites_in_the_same_respect
    (Person Kind : Type)
    (animal : Person)
    (nature sight : Kind)
    (has due : Person → Kind → Prop)
    (natureGood : has animal nature)
    (blindness : due animal sight ∧ ¬ has animal sight)
    : (nature ≠ sight ∧ has animal nature) ∧ ¬ (has animal sight ∧ ¬ has animal sight) := by
  have d : nature ≠ sight := fun e => blindness.2 (e ▸ natureGood)
  exact ⟨⟨d,natureGood⟩,fun both => both.2 both.1⟩

/-- ST I. 48.3, ad 4 The prophet condemns an inversion of judgment. -/
theorem calling_a_person_good_by_nature_and_bad_by_fault_does_not_call_the_nature_bad_as_nature
    (Person Kind : Type)
    (person : Person)
    (nature fault : Kind)
    (goodIn badIn : Person → Kind → Prop)
    (creation : goodIn person nature)
    (wrong : badIn person fault)
    (opposition : ∀ p r, goodIn p r → ¬ badIn p r)
    : (goodIn person nature ∧ badIn person fault) ∧ (nature ≠ fault ∧ ¬ badIn person nature) := by
  have no := opposition _ _ creation
  have d : nature ≠ fault := fun e => no (e.symm ▸ wrong)
  exact ⟨⟨creation,wrong⟩,d,no⟩

end Aquinas.Prima
