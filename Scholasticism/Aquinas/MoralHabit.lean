import Scholasticism.Aquinas.MoralAngerEffects

namespace Aquinas.MoralHabit

/-- I-II.49.1. A habit is a disposition of how a subject stands in itself or toward another and so is a quality. -/
theorem habit_in_the_qualitative_sense
    {H : Type}
    (habit disposition manner quality : H → Prop)
    (h : H)
    (order : ∀ x, habit x → disposition x)
    (mode : ∀ x, disposition x → manner x)
    (category : ∀ x, manner x → quality x)
    (acquired : habit h) :
    quality h := category h (mode h (order h acquired))

/-- I-II.49.2. The reference of a disposition to the subject’s nature introduces the measure of good or bad. -/
theorem habit_assessed_against_nature
    {H : Type}
    (habit fitting orderedToNature rightlyDisposed : H → Prop)
    (h : H)
    (orientation : ∀ x, habit x → orderedToNature x)
    (norm : ∀ x, orderedToNature x → fitting x → rightlyDisposed x)
    (d : habit h)
    (measure : fitting h) :
    rightlyDisposed h := norm h (orientation h d) measure

/-- I-II.49.3. Nature is ordered onward to operation, carrying its dispositions into a relation to operation. -/
theorem habit_ordered_to_operation_through_nature
    {G : Type}
    (ordered : G → G → Prop)
    (disposition nature operation : G)
    (form : ordered disposition nature)
    (telos : ordered nature operation)
    (mediated : ∀ x y z, ordered x y → ordered y z → ordered x z) :
    ordered disposition operation := mediated disposition nature operation form telos

/-- I-II.49.4. A subject open to only one determination lacks the alternatives necessary for an operative habit. -/
theorem unique_determination_excludes_habitual_disposition
    {P A : Type}
    (can : P → A → Prop)
    (admitsHabit : P → Prop)
    (p : P)
    (alternatives : ∀ s, admitsHabit s → ∃ a b, can s a ∧ can s b ∧ a ≠ b)
    (fixed : ∀ a b, can p a → can p b → a = b) :
    ¬ admitsHabit p := by
  intro possible
  obtain ⟨a, b, ha, hb, distinct⟩ := alternatives p possible
  exact distinct (fixed a b ha hb)

end Aquinas.MoralHabit
