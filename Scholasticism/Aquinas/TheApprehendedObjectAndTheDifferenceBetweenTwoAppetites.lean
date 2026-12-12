import Scholasticism.Aquinas.NaturalInclinationAndTheGoodsAnAnimalApprehends

namespace Aquinas.Prima

/-- ST I. 80.2, arg. 1 A thing and the feature by which it moves desire. -/
theorem the_same_piece_of_food_can_be_apprehended_in_two_ways_while_remaining_one_thing
    (Person Kind : Type)
    (taste counsel : Person)
    (fruit : Kind)
    (object aspect : Person → Kind)
    (food : object taste = fruit ∧ object counsel = fruit)
    (reasons : aspect taste ≠ aspect counsel)
    : (object taste = object counsel ∧ taste ≠ counsel) ∧ ¬ (∀ x y, object x = object y → aspect x = aspect y) := by
  exact knowing_a_thing_and_desiring_it_can_share_their_material_object_with_different_formal_aspects Person Kind taste counsel fruit object aspect food reasons

/-- ST I. 80.2, arg. 2 The direction of appetite toward individual things. -/
theorem a_desire_directed_to_an_individual_thing_can_apply_a_reason_that_also_reaches_another_individual
    (Kind : Type)
    (chosen other : Kind)
    (reason endOfDesire : Kind → Prop)
    (particular : endOfDesire chosen)
    (common : reason chosen ∧ reason other)
    (distinct : chosen ≠ other)
    : (endOfDesire chosen ∧ reason chosen) ∧ ¬ (∀ k, reason k → k = chosen) := by
  exact ⟨⟨particular,common.1⟩,fun single => distinct (single _ common.2).symm⟩

/-- ST I. 80.2, arg. 3 The motor power in humans and other animals. -/
theorem two_ways_of_directing_motion_can_share_the_same_bodily_instrument
    (Person Kind : Type)
    (wish urge : Person)
    (legs : Kind)
    (directs : Person → Kind → Prop)
    (higher : directs wish legs)
    (lower : directs urge legs)
    (difference : wish ≠ urge)
    : (∃ k, directs wish k ∧ directs urge k) ∧ ¬ (∀ x y k, directs x k → directs y k → x = y) := by
  exact ⟨⟨_,higher,lower⟩,fun only => difference (only _ _ _ higher lower)⟩

/-- ST I. 80.2, s. c. Natural authority and what actually prevails. -/
theorem the_higher_appetites_natural_authority_can_coexist_with_a_particular_case_in_which_the_lower_prevails
    (Person Kind : Type)
    (wish urge : Person)
    (deliberate weak : Kind)
    (authority : Person → Nat)
    (moves : Kind → Person → Person → Prop)
    (ordered : authority urge < authority wish)
    (cases : moves deliberate wish urge ∧ moves weak urge wish)
    (contrary : ¬ moves weak wish urge)
    : (wish ≠ urge ∧ moves deliberate wish urge ∧ moves weak urge wish) ∧ ¬ (∀ k, moves k wish urge) := by
  have d : wish ≠ urge := fun e => Nat.lt_irrefl _ (e ▸ ordered)
  exact ⟨⟨d,cases⟩,fun all => contrary (all weak)⟩

/-- ST I. 80.2, co. The object, the moved mover and the animal. -/
theorem the_object_of_desire_can_move_appetite_without_being_changed_by_the_animals_locomotion
    (Person : Type)
    (good appetite animal : Person)
    (initiates : Person → Person → Prop)
    (changed : Person → Prop)
    (unmoved : ¬ changed good)
    (middle : initiates good appetite ∧ changed appetite)
    (motion : initiates appetite animal ∧ changed animal)
    : (∃ x, initiates good x ∧ changed x ∧ initiates x animal) ∧ good ≠ appetite ∧ good ≠ animal := by
  exact ⟨⟨_,middle.1,middle.2,motion.1⟩,fun e => unmoved (e ▸ middle.2),fun e => unmoved (e ▸ motion.2)⟩

/-- ST I. 80.2, co. What fixes the kind of a receptive power. -/
theorem the_two_kinds_of_apprehended_mover_individuate_passive_appetites_under_the_proportion_to_their_own_active_principle
    (Person Kind : Type)
    (will urge : Person)
    (intelligible sensible fruit : Kind)
    (motive endOfAct : Person → Kind)
    (higher : motive will = intelligible)
    (lower : motive urge = sensible)
    (difference : intelligible ≠ sensible)
    (food : endOfAct will = fruit ∧ endOfAct urge = fruit)
    : will ≠ urge ∧ endOfAct will = endOfAct urge := by
  exact ⟨intellectual_and_sensory_appetite_have_different_movers Person Kind will urge intelligible sensible motive higher lower difference,food.1.trans food.2.symm⟩

/-- ST I. 80.2, ad 1 Apprehension belongs to the object as mover. -/
theorem the_absence_of_apprehension_excludes_an_objects_actually_moving_the_elicited_appetite
    (Person Kind : Type)
    (before after : Person)
    (food : Kind)
    (present apprehended moves : Person → Kind → Prop)
    (hidden : present before food ∧ ¬ apprehended before food)
    (discovery : moves after food)
    (throughKnowledge : ∀ t x, moves t x → apprehended t x)
    : (¬ moves before food ∧ apprehended after food) ∧ ¬ (∀ t x, present t x → moves t x) := by
  have no : ¬ moves before food := fun h => hidden.2 (throughKnowledge _ _ h)
  exact ⟨⟨no,throughKnowledge _ _ discovery⟩,fun all => no (all _ _ hidden.1)⟩

/-- ST I. 80.2, ad 2 Hatred of a class in the Rhetoric. -/
theorem opposition_to_a_class_of_acts_or_agents_can_apply_to_two_individuals_under_one_reason
    (Person : Type)
    (first second : Person)
    (fallsUnder disapproved : Person → Prop)
    (classRule : ∀ x, fallsUnder x → disapproved x)
    (members : fallsUnder first ∧ fallsUnder second)
    (separate : first ≠ second)
    : (disapproved first ∧ disapproved second) ∧ ¬ (∀ x, fallsUnder x → x = first) := by
  exact ⟨⟨classRule _ members.1,classRule _ members.2⟩,fun single => separate (single _ members.2).symm⟩

/-- ST I. 80.2, ad 2 Knowledge and virtue as desired goods. -/
theorem the_intellectual_desire_for_knowledge_can_reach_a_good_which_no_sense_presents_as_such
    (Kind : Type)
    (knowledge : Kind)
    (rational sensory presentedToSense : Kind → Prop)
    (learning : rational knowledge)
    (immaterial : ¬ presentedToSense knowledge)
    (mover : ∀ x, sensory x → presentedToSense x)
    : (rational knowledge ∧ ¬ sensory knowledge) ∧ ¬ (∀ x, rational x → sensory x) := by
  have no : ¬ sensory knowledge := fun h => immaterial (mover _ h)
  exact ⟨⟨learning,no⟩,fun all => no (all _ learning)⟩

/-- ST I. 80.2, ad 3 The particular premise and the instrument of motion. -/
theorem a_universal_practical_rule_reaches_this_occasion_only_through_the_judgment_that_it_falls_under_the_rule
    (Person Kind : Type)
    (agent : Person)
    (deed : Kind)
    (hasRole : Person → Prop)
    (appropriate : Kind → Prop)
    (directs : Person → Kind → Prop)
    (executedVia : Person → Kind → Prop)
    (universal : ∀ p k, hasRole p → appropriate k → directs p k)
    (recognition : hasRole agent ∧ appropriate deed)
    (instrument : ∀ p k, directs p k → executedVia p k)
    : directs agent deed ∧ executedVia agent deed := by
  have h := universal _ _ recognition.1 recognition.2
  exact ⟨h,instrument _ _ h⟩

end Aquinas.Prima
