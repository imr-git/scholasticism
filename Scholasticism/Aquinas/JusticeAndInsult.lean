import Scholasticism.Aquinas.JusticeAndAdvocates

namespace Aquinas.JusticeAndInsult

/-- II-II.72.1, co.. Aquinas extends the treatment of insult to a deed functioning as a sign of contempt. -/
theorem a_gesture_can_have_the_dishonoring_significance_of_words
    {A : Type}
    (gesture spoken signifiesContempt : A → Prop)
    (sign : A)
    (action : gesture sign)
    (wordless : ¬ spoken sign)
    (meaning : signifiesContempt sign) :
    ∃ a, gesture a ∧ signifiesContempt a ∧ ¬ spoken a := ⟨sign, action, meaning, wordless⟩

/-- II-II.72.2, co.. Verbal faults are assessed by intention, with a further distinction for grave effects caused through careless speech. -/
theorem a_joking_purpose_can_coexist_with_culpable_disregard_of_serious_harm
    {A : Type}
    (intendedAsJoke gravelyCareless whollyExcused : A → Prop)
    (speech : A)
    (jest : intendedAsJoke speech)
    (heedlessness : gravelyCareless speech)
    (accountability : ∀ a, whollyExcused a → ¬ gravelyCareless a) :
    intendedAsJoke speech ∧ ¬ whollyExcused speech := ⟨jest, fun h => accountability speech h heedlessness⟩

/-- II-II.72.3, co.. A reply made for the good of those who would be harmed by silence can be compatible with a disposition of patience. -/
theorem readiness_for_patience_need_not_require_silence_in_every_case
    {P : Type}
    (patient repliesForOthers : P → Prop)
    (person : P)
    (disposition : patient person)
    (response : repliesForOthers person) :
    ¬ (∀ p, patient p → ¬ repliesForOthers p) := fun h => h person disposition response

/-- II-II.72.4, co.. The connection with anger concerns the end the angry speaker seeks through injury to honor. -/
theorem the_desire_for_retaliation_can_motivate_dishonoring_speech
    {A : Type}
    (anger retaliationAim hurtfulSpeech : A → Prop)
    (act : A)
    (passion : anger act)
    (endReason : ∀ a, anger a → retaliationAim a)
    (expression : hurtfulSpeech act) :
    retaliationAim act ∧ hurtfulSpeech act := ⟨endReason act passion, expression⟩

end Aquinas.JusticeAndInsult
