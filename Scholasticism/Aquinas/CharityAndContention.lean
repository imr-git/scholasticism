import Scholasticism.Aquinas.CharityAndDiscord

namespace Aquinas.CharityAndContention

/-- II-II.38.1, co.. Someone can defend a truth by speech whose manner is disordered, separating the matter of dispute from its mode. -/
theorem defending_truth_and_speaking_with_due_moderation_are_separate_conditions
    {A : Type}
    (defendsTruth moderate whollyOrdered : A → Prop)
    (speech : A)
    (truth : defendsTruth speech)
    (manner : ¬ moderate speech)
    (virtue : ∀ a, whollyOrdered a → moderate a) :
    defendsTruth speech ∧ ¬ whollyOrdered speech := ⟨truth, fun h => manner (virtue speech h)⟩

/-- II-II.38.2, co.. The same self-preference that can divide wills can also express itself in insisting upon one’s own opinion in words. -/
theorem an_attachment_to_ones_own_excellence_can_appear_in_speech
    {A : Type}
    (prefersOwn insistsVerbally verbalContention : A → Prop)
    (person : A)
    (vainglory : prefersOwn person)
    (expression : insistsVerbally person)
    (contention : ∀ p, prefersOwn p → insistsVerbally p → verbalContention p) :
    verbalContention person := contention person vainglory expression

end Aquinas.CharityAndContention
