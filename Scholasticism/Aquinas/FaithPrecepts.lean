import Scholasticism.Aquinas.FaithIntellectualFaults

namespace Aquinas.FaithPrecepts

/-- II-II.16.1, co.. The scriptural profession before the precepts expresses the subjection in which receiving a law from God consists. -/
theorem receiving_divine_law_presupposes_some_recognition_of_its_lawgiver
    {A : Type}
    (receivesDivineLaw subjectToGod recognizesGod : A → Prop)
    (hearer : A)
    (reception : receivesDivineLaw hearer)
    (law : ∀ x, receivesDivineLaw x → subjectToGod x)
    (approach : ∀ x, subjectToGod x → recognizesGod x) :
    recognizesGod hearer := approach hearer (law hearer reception)

/-- II-II.16.2, co.. The teacher, meditation, and recurrent reminders in Deuteronomy exemplify provision for acquisition, use, and preservation of knowledge. -/
theorem precepts_for_learning_meditation_and_memory_have_distinct_offices
    {P : Type}
    (acquisition exercise preservation : P → Prop)
    (teaching meditation reminder : P)
    (learn : acquisition teaching)
    (ponder : exercise meditation)
    (recall : preservation reminder) :
    (∃ p, acquisition p) ∧ (∃ p, exercise p) ∧ (∃ p, preservation p) := ⟨⟨teaching, learn⟩, ⟨meditation, ponder⟩, ⟨reminder, recall⟩⟩

end Aquinas.FaithPrecepts
