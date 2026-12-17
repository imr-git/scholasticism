import Scholasticism.Aquinas.MoralFruits

namespace Aquinas.TheOpposedDirectionsAndTheVicesAddressedByPeace

/-- I-II.70.4 arg. 1 and ad 1. The relevant common class is operation. The healthy fruit and the corruption have a common source but receive different names. -/
theorem opposition_within_human_acts_does_not_require_that_vices_be_called_fruits
    {A : Type} (act fromTree natural fruit corruption : A → Prop) (ripe blight : A)
    (products : fromTree ripe ∧ fromTree blight) (health : natural ripe ∧ ¬ natural blight)
    (name : ∀ x, fromTree x → (fruit x ↔ natural x)) (decay : ∀ x, fromTree x → ¬ natural x → corruption x)
    (common : ∀ x, fromTree x → act x) :
    (act ripe ∧ act blight) ∧ fruit ripe ∧ (corruption blight ∧ ¬ fruit blight) := by
  exact ⟨⟨common _ products.1, common _ products.2⟩, (name _ products.1).mpr health.1,
    decay _ products.2 health.2, fun h => health.2 ((name _ products.2).mp h)⟩

/-- I-II.70.4 arg. 2 and ad 2. One good order excludes either of two violations, furnishing a finite counterexample to unique opposition. -/
theorem one_virtue_can_oppose_more_than_one_distinct_failure : ∃ (right : Bool × Bool → Prop) (excludes : Bool → (Bool × Bool) → Prop),
    right (true,true) ∧ excludes true (false,true) ∧ excludes true (true,false) ∧
    (∀ x, excludes true x → ¬ right x) ∧
    ¬ (∀ x y, excludes true x → excludes true y → x = y) := by
  let right := fun x : Bool × Bool => x.1 = true ∧ x.2 = true
  let excludes := fun (v : Bool) (x : Bool × Bool) => v = true ∧ ¬ right x
  have h₁ : excludes true (false,true) := ⟨rfl, fun h => (by decide : false ≠ true) h.1⟩
  have h₂ : excludes true (true,false) := ⟨rfl, fun h => (by decide : false ≠ true) h.2⟩
  exact ⟨right, excludes, ⟨rfl, rfl⟩, h₁, h₂, fun _ h => h.2,
    fun all => (by decide : (false,true) ≠ (true,false)) (all _ _ h₁ h₂)⟩

/-- I-II.70.4 s.c. and co. The opposed orientations apply to the governing appetite. They leave open the presence of a sensible good in the spiritual act. -/
theorem an_upward_orientation_excludes_the_contrary_turn_under_the_same_description
    {A : Type} (spiritual flesh upward downward sensible : A → Prop) (work : A)
    (actual : spiritual work ∧ sensible work) (higher : ∀ x, spiritual x → upward x)
    (lower : ∀ x, flesh x → downward x) (contrary : ∀ x, upward x → ¬ downward x) :
    (sensible work ∧ ¬ flesh work) ∧ ¬ (∀ x, sensible x → flesh x) := by
  have excluded := MoralFruits.a_work_cannot_follow_both_opposed_orders_in_the_same_respect
    spiritual flesh upward downward work actual.1 higher lower contrary
  exact ⟨⟨actual.2, excluded⟩, fun all => excluded (all work actual.2)⟩

/-- I-II.70.4 arg. 3 and co. Augustine's adaptation opposes peace to idolatry. When the positions of these items differ, opposition cannot be read as equality of positions. -/
theorem a_displaced_correspondence_in_the_list_can_still_express_an_opposition
    {F V : Type} (placeF : F → Nat) (placeV : V → Nat) (opposed : F → V → Prop)
    (peace : F) (idolatry thirdVice : V)
    (adaptation : opposed peace idolatry) (third : placeF peace = placeV thirdVice)
    (different : placeV thirdVice ≠ placeV idolatry) :
    (∃ f v, opposed f v ∧ placeF f ≠ placeV v) ∧
    ¬ (∀ f v, opposed f v → placeF f = placeV v) := by
  have apart : placeF peace ≠ placeV idolatry := fun eq => different (third.symm.trans eq)
  exact ⟨⟨peace,idolatry,adaptation,apart⟩, fun all => apart (all _ _ adaptation)⟩

/-- I-II.70.4 co. Augustine distinguishes healing hostility in oneself and bearing, treating and forgiving it in one's neighbor. The Summa condenses the first application. -/
theorem peace_in_oneself_and_three_responses_to_fault_in_others_can_address_the_same_vice
    {V R : Type} (social : V → Prop) (within towardOther : R → V → Prop)
    (hostility : V) (peace patience kindness goodness : R) (ill : social hostility)
    (selfCure : ∀ v, social v → within peace v)
    (care : ∀ v, social v → towardOther patience v ∧ towardOther kindness v ∧ towardOther goodness v)
    (functions : patience ≠ kindness) :
    within peace hostility ∧ towardOther goodness hostility ∧
    (∃ a b, a ≠ b ∧ towardOther a hostility ∧ towardOther b hostility) := by
  have h := care _ ill
  exact ⟨selfCure _ ill, h.2.2, patience, kindness, functions, h.1, h.2.1⟩

end Aquinas.TheOpposedDirectionsAndTheVicesAddressedByPeace
