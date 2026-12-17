import Scholasticism.Aquinas.ExerciseAndContinuity

namespace Aquinas.KnowingTheFatherAndTheSonAndJudgingAnUnfinishedLife

/-- I–II.3.2 ad 1. The abbreviated quotation illustrates an operation. Restoring the second object of knowledge preserves that inference and exposes a condition omitted by a Father-only reading. -/
theorem the_johannine_description_mentions_the_one_addressed_and_the_one_sent
    {P : Type} (lives eternal knowsFather knowsSent : P → Prop)
    (verse : ∀ p, eternal p ↔ knowsFather p ∧ knowsSent p)
    (incomplete : ∃ p, lives p ∧ knowsFather p ∧ ¬ knowsSent p) :
    (∀ p, eternal p → knowsFather p ∧ knowsSent p) ∧
      (∃ p, lives p ∧ ¬ eternal p) ∧ ¬ (∀ p, knowsFather p → eternal p) := by
  obtain ⟨w, live, first, missing⟩ := incomplete
  have insufficient : ∃ p, lives p ∧ ¬ (knowsFather p ∧ knowsSent p) :=
    ⟨w, live, fun both => missing both.2⟩
  obtain ⟨need, gap⟩ :=
    Aquinas.ExerciseAndContinuity.johannine_knowledge_distinguishes_eternal_life_from_bare_living
      lives eternal (fun p => knowsFather p ∧ knowsSent p) verse insufficient
  exact ⟨need, gap, fun all => missing (need w (all w first)).2⟩

/-- I–II.3.2 ad 4. Aristotle, Ethics I.9–10, qualifies the judgment about living persons by a complete life. Two histories may agree up to judgment and differ in their subsequent conditions. -/
theorem agreement_so_far_leaves_open_aristotles_condition_about_a_complete_life
    (present : Nat) :
    ∃ (steady changed : Nat → Prop), (∀ t, t ≤ present → (steady t ↔ changed t)) ∧
      (∀ t, steady t) ∧ (∃ t, present < t ∧ ¬ changed t) := by
  refine ⟨fun _ => True, fun t => t ≤ present, ?_, fun _ => trivial,
    present + 1, Nat.lt_succ_self _, Nat.not_succ_le_self _⟩
  exact fun _ h => ⟨fun _ => h, fun _ => trivial⟩

end Aquinas.KnowingTheFatherAndTheSonAndJudgingAnUnfinishedLife
