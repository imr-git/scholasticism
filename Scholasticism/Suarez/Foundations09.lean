/-! Arguments from Suárez, Disputation 9. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 9.1 §§5–7, 13–18, 20–24. A judgment is false when it asserts something that fails to obtain. An
    appearance can mislead before anyone assents to it, and attending to just one aspect of a thing
    can be accurate. Suárez treats talk of false appearances and deceptive things as derivative. -/
theorem falsity_in_judgment
    {α : Type u}
    (assertion appearance : α)
    (asserts agrees isFalseJudgment : α → Prop)
    (account : ∀ x, isFalseJudgment x ↔ asserts x ∧ ¬ agrees x)
    (inaccurateAssertion : asserts assertion ∧ ¬ agrees assertion)
    (mereAppearance : ¬ asserts appearance)
    : isFalseJudgment assertion ∧ ¬ isFalseJudgment appearance := by
  exact ⟨(account _).mpr inaccurateAssertion, fun h => mereAppearance ((account _).mp h).1⟩

/-- DM 9.2 §§4–10. Under ordinary conditions, evidence that necessitates assent guarantees truth. On
    Suárez’s further premise, assent where the evidence falls short involves an exercise of will. A
    false judgment then depends on the will for the act of assent even if perception or testimony
    explains its content. The restriction to ordinary conditions matters to his reply about
    miracles. -/
theorem origin_of_error
    {α : Type u}
    (judges necessitatedByEvidence trueJudgment willMoves : α → Prop)
    (evidence : ∀ a, necessitatedByEvidence a → trueJudgment a)
    (exercise : ∀ a, judges a → necessitatedByEvidence a ∨ willMoves a)
    : ∀ a, judges a → ¬ trueJudgment a → willMoves a := by
  intro a h err
  exact (exercise _ h).elim (fun he => (err (evidence _ he)).elim) id

/-- DM 9.3 §§7–8, 11–13. An object can be difficult for us to understand because its perfection exceeds
    our capacities, or because it offers too little for our way of understanding to grasp. Either
    mismatch can explain difficulty. In the first case the difficulty reflects a limit in the
    knower. -/
theorem disproportion_in_knowing
    {α : Type u}
    (higher lower : α)
    (exceedsCapacity tooIndeterminate disproportion hardForUs : α → Prop)
    (casesInQuestion : exceedsCapacity higher ∧ tooIndeterminate lower)
    (excess : ∀ x, exceedsCapacity x → disproportion x)
    (defect : ∀ x, tooIndeterminate x → disproportion x)
    (difficulty : ∀ x, disproportion x → hardForUs x)
    : hardForUs higher ∧ hardForUs lower := by
  exact ⟨difficulty _ (excess _ casesInQuestion.1), difficulty _ (defect _ casesInQuestion.2)⟩

end Suarez
