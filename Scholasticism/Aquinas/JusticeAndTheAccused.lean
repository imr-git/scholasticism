import Scholasticism.Aquinas.JusticeAndAccusation

namespace Aquinas.JusticeAndTheAccused

/-- II-II.69.1, co.. Aquinas distinguishes a demand within the judge’s lawful competence from one beyond it. -/
theorem the_historical_duty_to_answer_is_limited_by_the_questioners_office
    {Q : Type}
    (withinJurisdiction answerRequired : Q → Prop)
    (query : Q)
    (outside : ¬ withinJurisdiction query)
    (duty : ∀ q, answerRequired q → withinJurisdiction q) :
    ¬ answerRequired query := fun h => outside (duty query h)

/-- II-II.69.2, co.. Aquinas distinguishes omitting a statement from making a false assertion, while separately asking which truths the accused owes. -/
theorem silence_about_a_fact_and_asserting_its_negation_are_distinct
    {A : Type}
    (omitsStatement assertsFalsehood : A → Prop)
    (silence : A)
    (omission : omitsStatement silence)
    (noAssertion : ¬ assertsFalsehood silence) :
    ¬ (∀ a, omitsStatement a → assertsFalsehood a) := fun h => noAssertion (h silence omission)

/-- II-II.69.3, co.. Aquinas evaluates a request for review by distinguishing its purpose of correcting an injustice from an intention simply to obstruct judgment. -/
theorem an_appeal_for_redress_and_an_appeal_for_delay_have_different_ends
    {A E : Type}
    (purpose : A → E)
    (appealForRedress appealForObstruction : A)
    (redress delay : E)
    (justice : purpose appealForRedress = redress)
    (hindrance : purpose appealForObstruction = delay)
    (ends : redress ≠ delay) :
    appealForRedress ≠ appealForObstruction := fun h => ends (justice.symm.trans ((congrArg purpose h).trans hindrance))

/-- II-II.69.4, co.. Aquinas distinguishes just and unjust condemnation, so a conclusion requiring justice cannot be obtained merely from the fact of sentence. -/
theorem the_pronouncement_of_a_sentence_does_not_alone_establish_its_justice
    {S : Type}
    (pronounced just : S → Prop)
    (unjustSentence : S)
    (pronouncement : pronounced unjustSentence)
    (injustice : ¬ just unjustSentence) :
    ¬ (∀ s, pronounced s → just s) := fun h => injustice (h unjustSentence pronouncement)

end Aquinas.JusticeAndTheAccused
