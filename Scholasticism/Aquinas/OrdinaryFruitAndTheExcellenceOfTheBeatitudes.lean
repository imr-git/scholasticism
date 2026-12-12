import Scholasticism.Aquinas.MoralFruits

namespace Aquinas.OrdinaryFruitAndTheExcellenceOfTheBeatitudes

/-- I-II.70.2 arg. 1 and ad 1. The attribution to gifts reaches spiritual fruit by two intervening principles, while an ordinary work defeats conversion. -/
theorem attributing_the_beatitudes_to_gifts_proves_the_inclusion_in_one_direction
    {A : Type} (beatitude giftAct moved fruit : A → Prop) (ordinary : A)
    (attribution : ∀ x, beatitude x → giftAct x)
    (principle : ∀ x, giftAct x → moved x) (completion : ∀ x, moved x → fruit x)
    (ordinaryCase : fruit ordinary ∧ ¬ beatitude ordinary) :
    (∀ x, beatitude x → fruit x) ∧ ¬ (∀ x, fruit x → beatitude x) := by
  exact ⟨fun x hx => completion x (principle x (attribution x hx)),
    fun all => ordinaryCase.2 (all ordinary ordinaryCase.1)⟩

/-- I-II.70.2 arg. 2 and ad 2. A model with two states shows precisely which transfer of the future equality to the present fails. -/
theorem coincidence_in_the_homeland_does_not_imply_coincidence_in_the_present : ∃ (fruit blessed : Bool → Bool → Prop),
    (∀ x, fruit true x ↔ blessed true x) ∧ (∃ x, fruit true x) ∧
    (∃ x, fruit false x ∧ blessed false x) ∧ (∃ x, fruit false x ∧ ¬ blessed false x) := by
  exact ⟨fun s x => s = false ∨ x = true, fun _ x => x = true,
    fun x => ⟨fun h => h.elim (fun h => absurd h (by decide)) id, Or.inr⟩,
    ⟨true, Or.inr rfl⟩, ⟨true, Or.inl rfl, rfl⟩, false, Or.inl rfl, by decide⟩

/-- I-II.70.2 arg. 3, co. and ad 3. Pleasing finality supplies the shared definition. The further condition of excellence yields strict inclusion when an ordinary instance is available. -/
theorem a_shared_account_of_delight_leaves_excellence_to_be_established
    {A : Type} (last joy excellent : A → Prop) (ordinary : A)
    (work : last ordinary ∧ joy ordinary) (lesser : ¬ excellent ordinary) :
    (∀ a, (last a ∧ joy a) ∧ excellent a → last a ∧ joy a) ∧
    ¬ (∀ a, last a ∧ joy a → (last a ∧ joy a) ∧ excellent a) :=
  MoralFruits.beatitudes_are_fruits_though_the_converse_fails
    (fun a => last a ∧ joy a) excellent ordinary work lesser

/-- I-II.70.2 s.c. A difference between lists bears on the species only if the divisions use a common respect. A pair of distinct, nonconstant classifiers can cover one and the same field. -/
theorem distinct_partitions_of_the_same_works_can_coexist : ∃ (byObject byDegree : Bool × Bool → Bool),
    (∃ x y, byObject x = byObject y ∧ byDegree x ≠ byDegree y) ∧
    (∃ x y, byDegree x = byDegree y ∧ byObject x ≠ byObject y) := by
  exact ⟨Prod.fst, Prod.snd, ⟨(false, false), (false, true), rfl, by decide⟩,
    (false, false), (true, false), rfl, by decide⟩

/-- I-II.70.2 ad 2. Unqualified completion identifies the fruit of eternal life and future happiness once the end is unique; present goods may only complete a particular operation. -/
theorem absolute_perfection_can_identify_the_final_fruit_under_a_common_end
    {G : Type} (absolute : G → Prop) (harvest happiness present : G)
    (fulfilled : absolute harvest ∧ absolute happiness)
    (unique : ∀ x y, absolute x → absolute y → x = y)
    (onTheWay : ¬ absolute present) : harvest = happiness ∧ present ≠ harvest := by
  exact ⟨unique _ _ fulfilled.1 fulfilled.2, fun heq => onTheWay (heq.symm ▸ fulfilled.1)⟩

end Aquinas.OrdinaryFruitAndTheExcellenceOfTheBeatitudes
