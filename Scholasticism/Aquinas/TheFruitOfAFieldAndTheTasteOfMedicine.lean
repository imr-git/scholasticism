import Scholasticism.Aquinas.MoralFruits

namespace Aquinas.TheFruitOfAFieldAndTheTasteOfMedicine

/-- I-II.70.1 arg. 1 and ad 1. Two stages of fruitfulness are compatible with a final term beyond which the relation stops. -/
theorem a_fruit_can_have_a_further_fruit_in_a_chain_that_ends : ∃ (bears : Nat → Nat → Prop), bears 0 1 ∧ bears 1 2 ∧
    (¬ ∃ y, bears 2 y) ∧ ¬ (∀ x y, bears x y → ∃ z, bears y z) := by
  let bears := fun (x y : Nat) => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  have first : bears 0 1 := Or.inl ⟨rfl, rfl⟩
  have second : bears 1 2 := Or.inr ⟨rfl, rfl⟩
  have last : ¬ ∃ y, bears 2 y := by
    rintro ⟨y, h | h⟩ <;> omega
  exact ⟨bears, first, second, last, fun all => last (all 1 2 second)⟩

/-- I-II.70.1 arg. 2 and ad 2. Health is the end, taste can delight in a means, and a bitter medicine can be willed solely for the end. -/
theorem a_sweet_remedy_can_please_by_its_taste_while_both_remedies_are_taken_for_health : ∃ (endForPatient pleasantTaste takenForHealth : Nat → Prop),
    endForPatient 0 ∧ takenForHealth 1 ∧ takenForHealth 2 ∧
    pleasantTaste 1 ∧ ¬ pleasantTaste 2 ∧ ¬ endForPatient 1 ∧
    ¬ (∀ x, pleasantTaste x → endForPatient x) := by
  refine ⟨fun x => x = 0, fun x => x = 1, fun x => x = 1 ∨ x = 2,
    rfl, Or.inl rfl, Or.inr rfl, rfl, by decide, by decide, ?_⟩
  exact fun h => (by decide : (1 : Nat) ≠ 0) (h 1 rfl)

/-- I-II.70.1 co. Distinguish what the grower possesses from the delightful end intended in obtaining it. -/
theorem owning_the_field_and_the_tree_does_not_make_either_the_harvest
    {X : Type} (owns final delightful : X → Prop) (field tree crop : X)
    (property : owns field ∧ owns tree ∧ owns crop)
    (aim : ¬ final field ∧ ¬ final tree ∧ final crop) (sweet : delightful crop) :
    (∃ x, owns x ∧ final x ∧ delightful x) ∧
    (owns field ∧ ¬ (final field ∧ delightful field)) ∧
    (owns tree ∧ ¬ (final tree ∧ delightful tree)) := by
  exact ⟨⟨crop, property.2.2, aim.2.2, sweet⟩,
    ⟨property.1, fun h => aim.1 h.1⟩, property.2.1, fun h => aim.2.1 h.1⟩

/-- I-II.70.1 s.c. Distinguishing good and bad fruit licenses a judgment about the tree under the premise excluding such fruit from the other kind of tree. -/
theorem judging_the_tree_from_its_fruit_requires_a_sign_that_discriminates
    {T F : Type} (goodTree : T → Prop) (goodFruit : F → Prop) (bears : T → F → Prop)
    (tree : T) (sample : F) (observed : bears tree sample ∧ goodFruit sample)
    (discerns : ∀ t f, ¬ goodTree t → bears t f → ¬ goodFruit f) : goodTree tree := by
  exact Classical.byContradiction (fun h => discerns tree sample h observed.1 observed.2)

/-- I-II.70.1 co. and ad 1. The operation proceeds from a person under a higher principle. Its completion as an act leaves open a further end. -/
theorem the_same_operation_can_complete_the_agents_work_and_be_ordered_to_eternal_life
    {A : Type} (fromPerson fromSpirit fitting joy secondAct fruit ultimate : A → Prop)
    (a : A) (source : fromPerson a ∧ fromSpirit a)
    (operation : fitting a ∧ secondAct a) (delight : ∀ x, fitting x → joy x)
    (name : ∀ x, fromSpirit x → secondAct x → joy x → fruit x)
    (further : ¬ ultimate a) :
    fromPerson a ∧ fruit a ∧ ¬ (∀ x, fruit x → ultimate x) := by
  have h := MoralFruits.a_spiritual_fruit_is_an_operation_of_its_principle
    fromSpirit fitting joy secondAct fruit a ⟨source.2, operation⟩ delight name
  exact ⟨source.1, h, fun all => further (all a h)⟩

/-- I-II.70.1 arg. 3 and ad 3. The same name can designate distinct items according to whether the subject is exercising faith or has its stable principle. -/
theorem a_name_shared_by_a_habit_and_its_act_does_not_identify_their_bearers
    {X N : Type} (named : N → X → Prop) (act habit : X → Prop)
    (faith : N) (believing disposition : X)
    (usage : named faith believing ∧ named faith disposition)
    (exercise : act believing) (stable : habit disposition)
    (difference : ∀ x, act x → ¬ habit x) :
    believing ≠ disposition ∧ ¬ (∀ x, named faith x → habit x) ∧
    ¬ (∀ x, named faith x → act x) := by
  have separate := difference believing exercise
  exact ⟨fun eq => separate (eq.symm ▸ stable), fun all => separate (all _ usage.1),
    fun all => difference disposition (all _ usage.2) stable⟩

/-- I-II.70.1 ad 3. Augustine's fuller account distinguishes the object loved from the good for whose sake it is loved. -/
theorem loving_god_and_neighbor_can_preserve_different_grounds_of_love
    {X : Type} (lovesFor : X → X → Prop) (god self neighbor : X)
    (order : lovesFor god god ∧ lovesFor self god ∧ lovesFor neighbor god)
    (distinct : neighbor ≠ god) (uniqueEnd : ∀ x y, lovesFor x y → y = god) :
    (∃ endGood, lovesFor god endGood ∧ lovesFor neighbor endGood) ∧
    lovesFor self god ∧ ¬ lovesFor neighbor neighbor := by
  exact ⟨⟨god, order.1, order.2.2⟩, order.2.1, fun h => distinct (uniqueEnd _ _ h)⟩

end Aquinas.TheFruitOfAFieldAndTheTasteOfMedicine
