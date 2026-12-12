import Scholasticism.Aquinas.PermissionOfFaultAndTheGroundOfPenalty

namespace Aquinas.Prima

/-- ST I. 23.4, arg. 1 What the sun communicates. -/
theorem the_solar_analogy_gives_every_recipient_the_same_good_only_under_an_added_uniformity_premise
    (Person Kind : Type)
    (glory : Kind)
    (receptive shares : Person → Prop)
    (gift : Person → Kind → Prop)
    (sun : ∀ x, receptive x → shares x)
    (uniformity : ∀ x, shares x → gift x glory)
    : ∀ x y, receptive x → receptive y → (gift x glory ↔ gift y glory) := fun x y hx hy => ⟨fun _ => uniformity _ (sun _ hy),fun _ => uniformity _ (sun _ hx)⟩

/-- ST I. 23.4, arg. 2 Choice of someone not yet in existence. -/
theorem a_future_recipient_supplies_a_counterexample_if_election_requires_an_existing_object
    (Kind : Type)
    (futurePerson : Kind)
    (predestined chosen existing : Kind → Prop)
    (plan : predestined futurePerson)
    (futureOnly : ¬ existing futurePerson)
    (ordinaryChoice : ∀ x, chosen x → existing x)
    : ∃ x, predestined x ∧ ¬ chosen x := ⟨futurePerson,plan,fun h => futureOnly (ordinaryChoice _ h)⟩

/-- ST I. 23.4, arg. 3 The distributive reading of First Timothy. -/
theorem universal_saving_will_excludes_selection_only_if_every_instance_determines_the_conferred_good
    (Kind : Type)
    (wishes receives : Kind → Prop)
    (selection : Prop)
    (paul : ∀ x, wishes x)
    (undifferentiated : ∀ x, wishes x → receives x)
    (distinction : selection → (∃ x, ¬ receives x))
    : ¬ selection := fun h => (distinction h).elim (fun x hx => hx (undifferentiated x (paul x)))

/-- ST I. 23.4, s. c. The recipients of Ephesians 1. -/
theorem the_pronouns_in_ephesians_identify_those_called_chosen_before_the_world
    (Kind : Type)
    (person : Kind)
    (addressed chosenBefore ordainedToAdoption : Kind → Prop)
    (member : addressed person)
    (firstClause : ∀ x, addressed x → chosenBefore x)
    (secondClause : ∀ x, addressed x → ordainedToAdoption x)
    : ∃ x, chosenBefore x ∧ ordainedToAdoption x := ⟨person,firstClause _ member,secondClause _ member⟩

/-- ST I. 23.4, co. Love, election, predestination. -/
theorem directing_someone_to_glory_presupposes_both_willing_that_good_and_distinguishing_its_recipient
    (Kind : Type)
    (recipient : Kind)
    (predestined aimed chosen loved : Kind → Prop)
    (decree : predestined recipient)
    (endIntended : ∀ x, predestined x → aimed x)
    (preference : ∀ x, aimed x → chosen x)
    (willingGood : ∀ x, chosen x → loved x)
    : (chosen recipient ∧ loved recipient) ∧ ¬ (∃ x, predestined x ∧ ¬ loved x) := by
  have h := predestination_presupposes_election_and_love Kind predestined aimed chosen loved endIntended preference willingGood
  exact ⟨h _ decree,fun ⟨x,p,n⟩ => n (h _ p).2⟩

/-- ST I. 23.4, co. The opposite direction in ordinary choosing. -/
theorem the_explanatory_direction_of_divine_love_does_not_reverse_to_make_the_created_good_a_motive
    (Kind : Type)
    (appraisal affection love gift : Kind)
    (explains : Kind → Kind → Prop)
    (human : explains appraisal affection)
    (divine : explains love gift)
    (asymmetry : ∀ x y, explains x y → ¬ explains y x)
    : explains appraisal affection ∧ explains love gift ∧ ¬ explains gift love ∧ love ≠ gift := by
  have h := human_affection_can_follow_an_appraisal_while_divine_love_explains_the_created_goodness_it_bestows Kind appraisal affection love gift explains human divine asymmetry
  exact ⟨h.1,h.2.1,h.2.2,fun same => h.2.2 (same ▸ h.2.1)⟩

/-- ST I. 23.4, ad 1 General and particular communication. -/
theorem every_creature_can_share_some_good_without_every_creature_receiving_this_good
    (Person Kind : Type)
    (first other : Person)
    (special : Kind)
    (given : Person → Kind → Prop)
    (universal : ∀ x, (∃ g, given x g))
    (chosen : given first special)
    (difference : ¬ given other special)
    : (∃ g, given other g ∧ g ≠ special) ∧ first ≠ other := by
  obtain ⟨g,h⟩ := universal other
  exact ⟨⟨g,h,fun same => difference (same ▸ h)⟩,fun same => difference (same ▸ chosen)⟩

/-- ST I. 23.4, ad 2 Augustine’s elect before the world. -/
theorem the_future_recipient_can_be_chosen_without_a_preexisting_merit_or_an_error_about_who_will_exist
    (Kind : Type)
    (recipient : Kind)
    (chosen known existing sharesDivinity created earned : Kind → Prop)
    (election : chosen recipient)
    (knowledge : ∀ x, chosen x → known x)
    (futureOnly : ∀ x, chosen x → ¬ existing x)
    (eternity : ∀ x, sharesDivinity x → existing x)
    (fulfillment : ∀ x, chosen x → created x)
    (merit : ∀ x, earned x → existing x)
    : (known recipient ∧ created recipient ∧ ¬ sharesDivinity recipient) ∧ ¬ earned recipient := by
  have h := Lombard.the_two_referents_of_own_nature_leave_precreational_election_intact recipient chosen known existing sharesDivinity created election knowledge futureOnly eternity fulfillment
  exact ⟨⟨h.1.1,h.2.2,h.1.2⟩,fun e => h.2.1.2 (merit _ e)⟩

/-- ST I. 23.4, ad 3 The qualification reintroduced from I.19.6. -/
theorem willing_salvation_under_an_antecedent_consideration_need_not_amount_to_the_same_consequent_choice
    (Kind : Type)
    (antecedent consequent : Kind)
    (favors judges : Kind → Prop)
    (humanity : favors antecedent)
    (circumstances : judges consequent)
    (opposition : ∀ x, judges x → ¬ favors x)
    : antecedent ≠ consequent ∧ ¬ (favors antecedent → favors consequent) := by
  have h := consideration_of_an_individual_as_human_differs_from_considering_the_same_person_with_all_particular_circumstances Kind antecedent consequent favors judges humanity circumstances opposition
  exact ⟨h.1,fun implication => h.2 (implication humanity)⟩

end Aquinas.Prima
