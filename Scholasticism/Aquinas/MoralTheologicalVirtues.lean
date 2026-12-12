import Scholasticism.Aquinas.MoralCardinalVirtues

namespace Aquinas.MoralTheologicalVirtues

/-- I-II.62.1. Given participation in divine life as a human end and the proportion of an operative principle to its end, a natural principle is inadequate. -/
theorem supernatural_end_requires_a_superadded_principle
    {P G : Type}
    (natural : P → Prop)
    (directs : P → G → Prop)
    (withinNature : G → Prop)
    (beatitude : G)
    (participation : ¬ withinNature beatitude)
    (proportion : ∀ p g, natural p → directs p g → withinNature g)
    (gift : ∃ p, directs p beatitude) :
    ∃ p, directs p beatitude ∧ ¬ natural p := by
  obtain ⟨p, direction⟩ := gift
  exact ⟨p, direction, fun n => participation (proportion p beatitude n direction)⟩

/-- I-II.62.2. God as exceeding natural knowledge supplies a different formal object from goods under the measure of human reason. -/
theorem theological_and_natural_virtues_differ_in_species
    {H S : Type}
    (species : H → S)
    (exceedsHumanMeasure : H → Prop)
    (theological acquired : H)
    (revelation : exceedsHumanMeasure theological)
    (reason : ¬ exceedsHumanMeasure acquired)
    (specification : ∀ x y, species x = species y → (exceedsHumanMeasure x ↔ exceedsHumanMeasure y)) :
    species theological ≠ species acquired := fun h => reason ((specification theological acquired h).1 revelation)

/-- I-II.62.3. Assent supplies a revealed principle while hope tends toward attainable beatitude and charity unites the will to it. -/
theorem faith_hope_and_charity_supply_three_operations
    {P : Type}
    (assents tends unites : P → Prop)
    (faith hope charity : P)
    (faithAct : assents faith)
    (hopeAct : tends hope)
    (charityAct : unites charity)
    (intention : ∀ x, tends x → ¬ assents x)
    (unionWithEnd : ¬ unites hope) :
    faith ≠ hope ∧ hope ≠ charity := ⟨fun eq => intention hope hopeAct (eq ▸ faithAct), fun eq => unionWithEnd (eq ▸ charityAct)⟩

/-- I-II.62.4. Apprehension precedes hope and love in generation while charity gives faith and hope their complete form. -/
theorem generation_and_perfection_have_different_orders
    {A : Type}
    (generatedEarlier morePerfect : A → A → Prop)
    (faith hope charity : A)
    (apprehension : generatedEarlier faith hope)
    (attraction : generatedEarlier hope charity)
    (orderOfActs : ∀ x y z, generatedEarlier x y → generatedEarlier y z → generatedEarlier x z)
    (form : morePerfect charity faith ∧ morePerfect charity hope) :
    generatedEarlier faith charity ∧ morePerfect charity faith ∧ morePerfect charity hope := ⟨orderOfActs faith hope charity apprehension attraction, form⟩

end Aquinas.MoralTheologicalVirtues
