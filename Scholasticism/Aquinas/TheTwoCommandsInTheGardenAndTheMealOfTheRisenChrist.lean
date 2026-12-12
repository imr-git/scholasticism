import Scholasticism.Aquinas.TheSensationOfAnIntactBodyAndTheDrawingOfAdamsRib

namespace Aquinas.Prima

/-- ST I. 97.3, arg. 1 A loss short of dissolution. -/
theorem partial_loss_requiring_replacement_is_compatible_with_continued_life_of_the_whole
    (stock loss : Nat)
    (enough : 0 < loss ∧ loss < stock)
    : 0 < stock - loss ∧ stock - loss < stock ∧ stock - loss + loss = stock := by omega

/-- ST I. 97.3, arg. 2 What undergoes alteration?. -/
theorem a_nourishing_change_in_food_does_not_require_a_harmful_change_in_the_one_nourished
    (Entity : Type)
    (food recipient : Entity)
    (altered harmed : Entity → Prop)
    (meal : altered food ∧ ¬ harmed recipient)
    : (altered food ∧ ¬ harmed recipient) ∧ ¬ (∀ x y, altered x → harmed y) := by
  exact ⟨meal,fun all => meal.2 (all _ _ meal.1)⟩

/-- ST I. 97.3, arg. 3 A necessary means within a condition. -/
theorem preservation_on_every_obedient_course_does_not_make_food_dispensable_when_every_such_course_includes_eating
    (Course : Type)
    (obedient eats preserved : Course → Prop)
    (adam : Course)
    (caseGiven : obedient adam)
    (command : ∀ c, obedient c → eats c)
    (promise : ∀ c, obedient c → preserved c)
    : (eats adam ∧ preserved adam) ∧ ¬ (∃ c, obedient c ∧ preserved c ∧ ¬ eats c) := by
  exact ⟨⟨command _ caseGiven,promise _ caseGiven⟩,fun ⟨c,o,_,n⟩ => n (command _ o)⟩

/-- ST I. 97.3, arg. 4 Whether an ordinary bodily process conflicts with dignity. -/
theorem the_presence_of_a_residue_does_not_by_itself_make_every_instance_of_nutrition_indecorous
    (Course : Type)
    (original : Course)
    (residue released indecorous : Course → Prop)
    (remainder : residue original)
    (evacuation : ∀ c, residue c → released c)
    (provision : ¬ indecorous original)
    : (released original ∧ ¬ indecorous original) ∧ ¬ (∀ c, released c → indecorous c) := by
  have r := evacuation _ remainder
  exact ⟨⟨r,provision⟩,fun all => provision (all _ r)⟩

/-- ST I. 97.3, s. c. The grant and its exception. -/
theorem the_garden_precept_can_require_eating_from_allowed_trees_while_forbidding_the_tree_of_knowledge
    (Tree : Type)
    (permitted forbidden : Tree)
    (mayEat mustAvoid : Tree → Prop)
    (garden : mayEat permitted ∧ mustAvoid forbidden)
    (restriction : ∀ t, mustAvoid t → ¬ mayEat t)
    : (mayEat permitted ∧ ¬ mayEat forbidden) ∧ permitted ≠ forbidden ∧ ¬ (∀ t, mayEat t) := by
  have n := restriction _ garden.2
  exact ⟨⟨garden.1,n⟩,fun e => n (e ▸ garden.1),fun all => n (all _)⟩

/-- ST I. 97.3, co. Life communicated to the body in two ways. -/
theorem original_animal_life_and_risen_life_differ_in_need_for_food_even_if_both_subjects_are_preserved
    (State : Type)
    (initial finalState : State)
    (animalLife spiritualLife needsFood : State → Prop)
    (first : animalLife initial)
    (last : spiritualLife finalState)
    (vital : ∀ s, animalLife s → needsFood s)
    (glory : ∀ s, spiritualLife s → ¬ needsFood s)
    : (needsFood initial ∧ ¬ needsFood finalState) ∧ initial ≠ finalState := by
  have h := animal_life_requires_nutrition_even_under_a_gift_of_preservation State initial finalState animalLife spiritualLife needsFood first last vital glory
  exact ⟨h,fun e => h.2 (e ▸ h.1)⟩

/-- ST I. 97.3, co. Bede’s diagnostic example. -/
theorem the_risen_christs_demonstrative_meal_is_compatible_with_a_body_that_no_longer_depends_on_nourishment
    (State : Type)
    (first risenChrist : State)
    (innocent risen needsFood dies eats manifests : State → Prop)
    (original : innocent first ∧ ¬ dies first)
    (nutrition : ∀ x, innocent x → needsFood x)
    (finality : ∀ x, risen x → ¬ needsFood x)
    (resurrected : risen risenChrist)
    (meal : eats risenChrist)
    (showing : manifests risenChrist)
    : (needsFood first ∧ ¬ dies first) ∧ (eats risenChrist ∧ ¬ needsFood risenChrist) ∧ ¬ (∀ x, eats x → needsFood x) := by
  have h := Lombard.the_risen_christ_eating_to_show_his_flesh_does_not_restore_the_original_need_for_bodily_replenishment first risenChrist innocent risen needsFood dies eats manifests original nutrition finality resurrected meal showing
  exact ⟨h.1,⟨h.2.1.1,h.2.1.2.2⟩,h.2.2⟩

/-- ST I. 97.3, ad 1 The bodily reserve and its maintenance. -/
theorem the_need_to_replenish_a_partial_loss_follows_from_the_body_sustained_by_food_while_its_gift_of_preservation_is_external_to_its_tissues
    (stock loss : Nat)
    (limited : 0 < loss ∧ loss < stock)
    : stock - loss < stock ∧ stock - loss + loss = stock := by
  have h := partial_loss_requiring_replacement_is_compatible_with_continued_life_of_the_whole stock loss limited
  exact h.2

/-- ST I. 97.3, ad 2 The substance that is converted. -/
theorem transformation_of_the_food_and_perfection_of_the_recipient_have_distinct_bearers_and_distinct_effects
    (Entity : Type)
    (food person : Entity)
    (converted perfected harmed : Entity → Prop)
    (change : converted food ∧ perfected person)
    (integrity : ∀ x, perfected x → ¬ harmed x)
    : (converted food ∧ ¬ harmed person) ∧ ¬ (∀ x y, converted x → harmed y) := by
  have hs := a_nourishing_change_in_food_does_not_require_a_harmful_change_in_the_one_nourished Entity food person converted harmed ⟨change.1,integrity _ change.2⟩
  exact hs

/-- ST I. 97.3, ad 3 A positive and a negative command. -/
theorem omission_of_the_required_nourishment_and_eating_the_forbidden_fruit_give_two_ways_to_disobey_the_garden_precept
    (Course : Type)
    (fasting transgression : Course)
    (nourishes eatsForbidden obeys : Course → Prop)
    (cases : ¬ nourishes fasting ∧ eatsForbidden transgression)
    (positiveRule : ∀ c, obeys c → nourishes c)
    (negativeRule : ∀ c, obeys c → ¬ eatsForbidden c)
    : ¬ obeys fasting ∧ ¬ obeys transgression ∧ ¬ (∃ c, obeys c ∧ ¬ nourishes c) := by
  exact ⟨fun h => cases.1 (positiveRule _ h),fun h => negativeRule _ h cases.2,fun ⟨c,h,n⟩ => n (positiveRule _ h)⟩

/-- ST I. 97.3, ad 4 Quantity taken and composition of food. -/
theorem even_an_exact_ration_can_contain_a_part_unsuitable_for_nutrition
    (needed useful residue : Nat)
    (adequate : useful = needed)
    (remainder : 0 < residue)
    : needed < useful + residue ∧ useful + residue ≠ useful := by omega

end Aquinas.Prima
