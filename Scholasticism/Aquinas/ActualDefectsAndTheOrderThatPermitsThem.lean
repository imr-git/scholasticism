import Scholasticism.Aquinas.EvilAsPrivationAndAsAMoralDifference

namespace Aquinas.Prima

/-- ST I. 48.2, arg. 1 Dionysius and the proposed exhaustive division. -/
theorem excluding_a_defect_from_both_positive_things_and_sheer_nothing_would_exclude_it_only_under_an_exhaustive_dichotomy
    (Kind : Type)
    (defect : Kind)
    (found positive sheerNothing : Kind → Prop)
    (options : ∀ x, found x → positive x ∨ sheerNothing x)
    (distances : ¬ positive defect ∧ ¬ sheerNothing defect)
    : ¬ found defect ∧ ¬ (found defect ∧ ¬ positive defect) := by
  have no := fun h => (options _ h).elim distances.1 distances.2
  exact ⟨no,fun h => no h.1⟩

/-- ST I. 48.2, arg. 2 Two steps in reifying evil. -/
theorem inferring_a_subsisting_thing_from_a_true_attribution_requires_taking_the_copula_in_the_categorial_sense
    (Kind : Type)
    (loss : Kind)
    (trulyAttributed positive thing : Kind → Prop)
    (convertible : ∀ x, positive x ↔ thing x)
    (reify : ∀ x, trulyAttributed x → positive x)
    (noThing : ¬ thing loss)
    : ¬ trulyAttributed loss ∧ ¬ positive loss := by
  have no := fun h => noThing ((convertible _).mp h)
  exact ⟨fun h => no (reify _ h),no⟩

/-- ST I. 48.2, arg. 3 The whiter mixture in Aristotle’s Topics. -/
theorem a_whole_can_be_required_to_exclude_every_local_defect_only_under_a_partwise_measure_of_its_optimum
    (Person Kind : Type)
    (world : Kind)
    (part : Person)
    (belongs : Person → Kind → Prop)
    (loss : Person → Prop)
    (optimal : Kind → Prop)
    (criterion : ∀ w, optimal w → (∀ p, belongs p w → ¬ loss p))
    (occurrence : belongs part world ∧ loss part)
    : ¬ optimal world ∧ ¬ (∀ p, belongs p world → ¬ loss p) := ⟨fun h => criterion _ h _ occurrence.1 occurrence.2,fun rule => rule _ occurrence.1 occurrence.2⟩

/-- ST I. 48.2, s. c. Prohibitions, punishments and an actual case. -/
theorem an_actual_just_punishment_supplies_the_offense_presupposed_by_its_own_description
    (Person Kind : Type)
    (penalty : Kind)
    (imposed : Kind → Prop)
    (offense : Person → Prop)
    (forDeed : Kind → Person → Prop)
    (actual : imposed penalty)
    (justice : ∀ p, imposed p → (∃ x, forDeed p x ∧ offense x))
    : (∃ x, forDeed penalty x ∧ offense x) ∧ ¬ (∀ x, ¬ offense x) := by
  obtain ⟨x,p,e⟩ := justice _ actual
  exact ⟨⟨x,p,e⟩,fun all => all _ e⟩

/-- ST I. 48.2, co. Can fail and sometimes fails. -/
theorem actual_corruption_requires_an_occurrence_in_addition_to_the_existence_of_a_fallible_good
    (Person Kind : Type)
    (bearer : Person)
    (vulnerable : Person → Prop)
    (due holds : Person → Kind → Prop)
    (evilIn : Person → Prop)
    (lowerGrade : vulnerable bearer)
    (occurrence : ∀ x, vulnerable x → (∃ p, due x p ∧ ¬ holds x p))
    (definition : ∀ x p, due x p → ¬ holds x p → evilIn x)
    : (∃ p, due bearer p ∧ ¬ holds bearer p) ∧ (∃ x, evilIn x) := by
  obtain ⟨p,d,h⟩ := occurrence _ lowerGrade
  exact ⟨⟨p,d,h⟩,⟨bearer,definition _ _ d h⟩⟩

/-- ST I. 48.2, co. The scope of the occurrence premise. -/
theorem a_possible_history_with_a_loss_does_not_supply_an_actual_loss_in_a_different_history
    (Kind : Type)
    (actual alternative : Kind)
    (available loss : Kind → Prop)
    (choice : available actual ∧ available alternative)
    (histories : ¬ loss actual ∧ loss alternative)
    : (∃ h, available h ∧ loss h) ∧ (actual ≠ alternative ∧ ¬ loss actual) := by
  have d : actual ≠ alternative := fun e => histories.1 (e.symm ▸ histories.2)
  exact ⟨⟨alternative,choice.2,histories.2⟩,d,histories.1⟩

/-- ST I. 48.2, ad 1 Privation between possession and sheer negation. -/
theorem the_absence_of_a_due_capacity_differs_from_its_possession_and_from_the_absence_of_any_subject_entitled_to_it
    (Person Kind : Type)
    (eye : Person)
    (sight : Kind)
    (due present : Person → Kind → Prop)
    (privation : due eye sight ∧ ¬ present eye sight)
    : ¬ present eye sight ∧ ¬ (∀ x, ¬ due x sight) := ⟨privation.2,fun h => h _ privation.1⟩

/-- ST I. 48.2, ad 2 The is of a true judgment. -/
theorem blindness_can_be_truly_predicated_of_an_eye_even_if_it_adds_no_positive_form_to_the_eye
    (Person : Type)
    (eye : Person)
    (due sees trulyBlind positiveBlindForm : Person → Prop)
    (condition : due eye ∧ ¬ sees eye)
    (judgment : ∀ p, trulyBlind p ↔ due p ∧ ¬ sees p)
    (analysis : ∀ p, trulyBlind p → ¬ positiveBlindForm p)
    : (trulyBlind eye ∧ ¬ positiveBlindForm eye) ∧ ¬ (∀ p, trulyBlind p → positiveBlindForm p) := by
  have truth := (judgment _).mpr condition
  have lack := analysis _ truth
  exact ⟨⟨truth,lack⟩,fun rule => lack (rule _ truth)⟩

/-- ST I. 48.2, ad 3 Providence preserves the kinds it governs. -/
theorem providence_that_preserves_created_modes_leaves_room_for_both_defectible_and_indefectible_goods
    (Person Kind : Type)
    (world : Person)
    (particular : Kind)
    (partOf : Kind → Person → Prop)
    (indefectible specialFunction : Kind → Prop)
    (part : partOf particular world)
    (needed : specialFunction particular)
    (exclusive : ∀ p, indefectible p → ¬ specialFunction p)
    : (∃ p, partOf p world ∧ ¬ indefectible p) ∧ ¬ (∀ p, partOf p world → indefectible p) := an_animal_with_only_eyes_would_lose_a_capacity_needed_for_its_good_as_a_whole Person Kind world particular partOf indefectible specialFunction part needed exclusive

/-- ST I. 48.2, ad 3 The examples of justice and patience. -/
theorem some_goods_of_response_cannot_occur_if_every_wrong_that_would_call_for_them_is_excluded
    (Kind : Type)
    (rectifies endures injury : Kind → Prop)
    (responseTo : Kind → Kind → Prop)
    (justice : ∀ r, rectifies r → (∃ i, injury i ∧ responseTo r i))
    (patience : ∀ r, endures r → (∃ i, injury i ∧ responseTo r i))
    : (∀ r, rectifies r ∨ endures r → (∃ i, injury i)) ∧ ((∀ i, ¬ injury i) → (∀ r, ¬ (rectifies r ∨ endures r))) := by
  have requires (r : Kind) (h : rectifies r ∨ endures r) : ∃ i, injury i := by
    obtain ⟨i,p,_⟩ := h.elim (justice r) (patience r)
    exact ⟨i,p⟩
  exact ⟨requires,fun no r h => by obtain ⟨i,p⟩ := requires r h; exact no _ p⟩

/-- ST I. 48.2, arg. 1 Which term is farther from which. -/
theorem the_distance_of_evil_from_the_good_and_its_distance_from_nonbeing_are_different_comparisons
    (evilFromGood evilFromNothing nothingFromGood : Nat)
    (ranks : evilFromGood = 2 ∧ evilFromNothing = 1 ∧ nothingFromGood = 1)
    : nothingFromGood < evilFromGood ∧ ¬ (evilFromGood < evilFromNothing) := by
  obtain ⟨a,b,c⟩ := ranks
  omega

end Aquinas.Prima
