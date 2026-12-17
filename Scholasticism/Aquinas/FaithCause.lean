import Scholasticism.Aquinas.FaithInItsSubjects

namespace Aquinas.FaithCause

/-- II-II.6.1, co.. Aquinas uses the divergent responses of hearers of one message to distinguish external proposal from the interior cause of faith. -/
theorem common_proclamation_is_insufficient_to_explain_different_assents
    {A C : Type}
    (hears : A → C)
    (assents : A → Prop)
    (believer dissenter : A)
    (oneSermon : hears believer = hears dissenter)
    (responses : assents believer ∧ ¬ assents dissenter) :
    ¬ (∀ x y, hears x = hears y → (assents x ↔ assents y)) := fun h => responses.2 ((h believer dissenter oneSermon).1 responses.1)

/-- II-II.6.2, co.. The received intellectual habit can have a divine cause when the charity forming its exercise is absent. -/
theorem the_gift_of_faith_and_its_lack_of_form_have_different_explanations
    {H : Type}
    (faithHabit causedByGod formedByCharity : H → Prop)
    (h : H)
    (gift : faithHabit h)
    (source : ∀ x, faithHabit x → causedByGod x)
    (privation : ¬ formedByCharity h) :
    causedByGod h ∧ ¬ formedByCharity h := ⟨source h gift, privation⟩

end Aquinas.FaithCause
