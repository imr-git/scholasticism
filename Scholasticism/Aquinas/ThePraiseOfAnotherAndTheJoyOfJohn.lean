import Scholasticism.Aquinas.MoralDelightCauses

namespace Aquinas.ThePraiseOfAnotherAndTheJoyOfJohn

/-- I-II.32.5 co., ad 1, ad 3. Each route connects the other's act to the
subject, but the connection by an effect does not have to be an affection. -/
theorem anothers_act_can_be_connected_by_effect_appraisal_or_affection
    {A : Type} (act : A) (benefits informs shares enjoyed : A → Prop)
    (occasion : benefits act ∨ informs act ∨ shares act)
    (effect : ∀ a, benefits a → enjoyed a) (appraisal : ∀ a, informs a → enjoyed a)
    (affection : ∀ a, shares a → enjoyed a) :
    enjoyed act ∧ ∃ (benefit shared pleasure : Bool → Prop),
      (∀ a, benefit a → pleasure a) ∧ benefit false ∧ pleasure false ∧ ¬ shared false := by
  refine ⟨occasion.elim (effect act) (fun h => h.elim (appraisal act) (affection act)), ?_⟩
  exact ⟨fun _ => True, fun a => a = true, fun _ => True, fun _ _ => trivial,
    trivial, trivial, Bool.noConfusion⟩

/-- I-II.32.5 co. Receiving the testimony of a good and wise witness
can give greater delight in praise. The comparison concerns the strength
of the estimate formed, and does not establish the hearer's virtue. -/
theorem the_greater_credit_given_to_a_witness_can_increase_the_pleasure_of_praise
    {P : Type} (praises : P → P → Prop) (credible estimates delights : P → Prop)
    (weight pleasure : P → Nat) (wise other hearer : P)
    (says : praises wise hearer) (trusted : credible wise)
    (witness : ∀ x y, credible x → praises x y → estimates y)
    (response : ∀ x, estimates x → delights x) (higher : weight other < weight wise)
    (degrees : ∀ x y, weight x < weight y → pleasure x < pleasure y) :
    delights hearer ∧ pleasure other < pleasure wise :=
  ⟨MoralDelightCauses.praise_can_give_pleasure_through_appraisal praises credible estimates
    delights wise hearer says trusted witness response, degrees other wise higher⟩

/-- I-II.32.5 co. Flattery gives a test case separating the pleasure
of taking oneself to be good from the truth of the praise. -/
theorem delight_at_apparent_praise_is_compatible_with_a_false_estimate : 
    ∃ (praised believes actuallyGood enjoys : Bool → Prop),
      (∀ h, praised h → believes h → enjoys h) ∧
      (praised false ∧ believes false ∧ enjoys false ∧ ¬ actuallyGood false) ∧
      (praised true ∧ believes true ∧ actuallyGood true) ∧
      ¬ (∀ h, enjoys h → actuallyGood h) := by
  refine ⟨fun _ => True, fun _ => True, fun h => h = true, fun _ => True,
    fun _ _ _ => trivial, ⟨trivial,trivial,trivial,Bool.noConfusion⟩, ⟨trivial,trivial,rfl⟩, ?_⟩
  exact fun law => Bool.noConfusion (law false trivial)

/-- I-II.32.5 s.c., arg. 2, ad 2. The elder supplies witnesses among
the children. The existential premise leaves open the scope of his joy. -/
theorem the_children_found_walking_in_truth_supply_a_witness_without_a_universal_claim
    {P : Type} (child walks welcomes : P → Prop) (testimony : ∃ p, child p ∧ walks p ∧ welcomes p) :
    (∃ p, child p ∧ welcomes p) ∧
    (∃ (isChild upright glad : Bool → Prop), (∃ p, isChild p ∧ upright p ∧ glad p) ∧
      ¬ (∀ p, isChild p → upright p) ∧ ¬ (∀ p, isChild p → glad p)) := by
  obtain ⟨p, c, _, j⟩ := testimony
  refine ⟨⟨p,c,j⟩,fun _ => True,fun x => x = true,fun x => x = true,⟨true,trivial,rfl,rfl⟩,?_,?_⟩
  all_goals exact fun all => Bool.noConfusion (all false trivial)

/-- I-II.32.5 co., ad 3. The friend and the observer can be two agents.
The observed act can arise wholly from the friend's habit. -/
theorem friendship_can_make_a_good_action_ones_own_in_affection_while_its_habit_remains_anothers :
    ∃ (hasHabit acts : Bool → Prop) (esteems enjoys : Bool → Bool → Prop),
      (∀ p, acts p → hasHabit p) ∧ acts true ∧ ¬ hasHabit false ∧
      (esteems false true ∧ enjoys false true) ∧
      ¬ (∀ p q, enjoys p q → hasHabit p) := by
  refine ⟨fun p => p = true,fun p => p = true,fun _ q => q = true,fun _ q => q = true,
    fun _ h => h,rfl,Bool.noConfusion,⟨rfl,rfl⟩,?_⟩
  exact fun all => Bool.noConfusion (all false true rfl)

/-- I-II.32.5 co. Hatred may make an enemy's offence welcome as his evil.
Paul supplies the separate premise about charity and rejoicing in iniquity. -/
theorem taking_pleasure_in_a_neighbors_wrong_as_wrong_excludes_charity_in_that_response
    {A : Type} (act : A) (wrong welcomesFromHatred welcomesWrong charitable : A → Prop)
    (offence : wrong act) (hatred : welcomesFromHatred act)
    (aspect : ∀ a, wrong a → welcomesFromHatred a → welcomesWrong a)
    (paul : ∀ a, charitable a → ¬ welcomesWrong a) :
    welcomesWrong act ∧ ¬ charitable act := by
  have welcome := aspect act offence hatred
  exact ⟨welcome,fun charity => paul act charity welcome⟩

end Aquinas.ThePraiseOfAnotherAndTheJoyOfJohn
