import Scholasticism.Aquinas.ProdigalityAndMeasure

namespace Aquinas.EquityAndTheLetter

/-- II-II.120.1, co.. The exceptional deposit case defeats an unrestricted inference from literal compliance to justice. -/
theorem a_return_of_property_can_follow_the_letter_yet_defeat_the_common_good
    {A : Type}
    (followsOrdinaryRule gravelyHarmsCommunity equitable : A → Prop)
    (returnAct : A)
    (letter : followsOrdinaryRule returnAct)
    (exceptionalHarm : gravelyHarmsCommunity returnAct)
    (commonEnd : ∀ a, gravelyHarmsCommunity a → ¬ equitable a) :
    ¬ (∀ a, followsOrdinaryRule a → equitable a) := fun h => commonEnd returnAct exceptionalHarm (h returnAct letter)

/-- II-II.120.2, co.. Aquinas treats equity as a subjective part of justice and as a higher rule for legal justice in the exceptional case. -/
theorem equity_can_be_justice_and_govern_a_particular_application_of_the_letter
    {A : Type}
    (equity servesDueRight isJustice directsLetter : A → Prop)
    (judgmentAct : A)
    (equitable : equity judgmentAct)
    (endOfJustice : ∀ a, equity a → servesDueRight a)
    (genus : ∀ a, servesDueRight a → isJustice a)
    (priority : ∀ a, equity a → directsLetter a) :
    isJustice judgmentAct ∧ directsLetter judgmentAct := ⟨genus judgmentAct (endOfJustice judgmentAct equitable), priority judgmentAct equitable⟩

end Aquinas.EquityAndTheLetter
