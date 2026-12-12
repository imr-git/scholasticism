import Scholasticism.Aquinas.FaithHeresy

namespace Aquinas.FaithApostasy

/-- II-II.12.1, co.. Someone who abandons a special religious commitment while retaining faith distinguishes two kinds of withdrawal. -/
theorem withdrawal_from_a_special_vow_need_not_remove_faith
    {A : Type}
    (abandonedVow retainsFaith : A → Prop)
    (person : A)
    (departure : abandonedVow person)
    (foundationRemains : retainsFaith person) :
    ¬ (∀ x, abandonedVow x → ¬ retainsFaith x) := fun h => h person departure foundationRemains

/-- II-II.12.2, co.. When the proposed consequence requires a further public judgment, an instance without that judgment cannot establish the consequence from change of confession alone. -/
theorem confessional_departure_is_distinct_from_a_judicial_sentence
    {A : Type}
    (departed publiclyJudged judicialConsequence : A → Prop)
    (person : A)
    (departure : departed person)
    (noSentence : ¬ publiclyJudged person)
    (condition : ∀ x, judicialConsequence x → publiclyJudged x) :
    departed person ∧ ¬ judicialConsequence person := ⟨departure, fun h => noSentence (condition person h)⟩

end Aquinas.FaithApostasy
