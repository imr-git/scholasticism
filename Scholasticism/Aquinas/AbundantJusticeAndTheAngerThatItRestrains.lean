import Scholasticism.Aquinas.TheAngerOfMatthewAndTheOrderOfVoluntaryPassionDisputed

namespace Aquinas.AbundantJusticeAndTheAngerThatItRestrains

/-- I-II.73.4 arg. 1. Under the reading of the Greek as much strength, attaining a given high threshold does not establish a maximum. The Latin wording in the objection supplies a different premise. -/
theorem great_strength_under_a_threshold_reading_need_not_be_greatest_among_all_comparands
    (threshold : Nat) :
    ∃ strength : Bool → Nat, threshold < strength true ∧
      ¬ (∀ x, strength x ≤ strength true) := by
  let strength : Bool → Nat := fun x => if x then threshold + 1 else threshold + 2
  refine ⟨strength, by simp [strength], ?_⟩
  intro greatest
  have h := greatest false
  simp [strength] at h

/-- I-II.73.4 arg. 1 and ad 1. The prevention argument requires restraint of the culpable disposition. II-II.158.1 supplies the distinction from a measured movement of anger. -/
theorem restraint_of_disordered_anger_leaves_room_for_zeal_governed_by_reason
    {A : Type} (sensitive regulated broad narrow prevented : A → Prop)
    (zeal lapse : A) (movement : sensitive zeal) (measure : regulated zeal)
    (broadUse : ∀ a, sensitive a → broad a) (narrowUse : ∀ a, narrow a → ¬ regulated a)
    (fault : narrow lapse) (rule : ∀ a, prevented a ↔ narrow a) :
    prevented lapse ∧ (broad zeal ∧ ¬ prevented zeal) ∧
    ¬ (∀ a, broad a → prevented a) := by
  have senses := TheAngerOfMatthewAndTheOrderOfVoluntaryPassionDisputed.jeromes_prohibition_can_cover_the_narrow_sense_while_a_regulated_movement_satisfies_the_broader_sense
    sensitive regulated broad narrow zeal movement measure broadUse narrowUse
  have remains : ¬ prevented zeal := fun h => senses.2 ((rule zeal).1 h)
  exact ⟨(rule lapse).2 fault, ⟨senses.1, remains⟩, fun all => remains (all zeal senses.1)⟩

end Aquinas.AbundantJusticeAndTheAngerThatItRestrains
