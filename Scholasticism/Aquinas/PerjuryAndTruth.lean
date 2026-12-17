import Scholasticism.Aquinas.TestingGod

namespace Aquinas.PerjuryAndTruth

/-- II-II.98.1, co.. Confirmation in the article requires establishing the truth of what the speaker affirms. -/
theorem a_false_claim_cannot_attain_the_confirmatory_end_of_an_oath
    {A : Type}
    (achievesConfirmation trueContent falseContent : A → Prop)
    (oath : A)
    (falseClaim : falseContent oath)
    (contradiction : ∀ a, falseContent a → ¬ trueContent a)
    (confirmation : ∀ a, achievesConfirmation a → trueContent a) :
    ¬ achievesConfirmation oath := fun h => contradiction oath falseClaim (confirmation oath h)

/-- II-II.98.2, co.. Aquinas interprets the act as implying either ignorance of the truth or willingness to attest a falsehood, each inconsistent with due reverence. -/
theorem calling_god_to_witness_falsehood_is_irreverent_under_either_imputation
    {A : Type}
    (falseInvocation imputesIgnorance imputesFalseTestimony irreverent : A → Prop)
    (act : A)
    (oath : falseInvocation act)
    (interpretation : ∀ a, falseInvocation a → imputesIgnorance a ∨ imputesFalseTestimony a)
    (knowledge : ∀ a, imputesIgnorance a → irreverent a)
    (veracity : ∀ a, imputesFalseTestimony a → irreverent a) :
    irreverent act := (interpretation act oath).elim (knowledge act) (veracity act)

/-- II-II.98.3, co.. The article distinguishes the moral kind of the act by the irreverence included in its formal description. -/
theorem perjury_is_grave_by_its_kind_on_the_contempt_premise
    {A : Type}
    (perjury includesDivineContempt graveByKind : A → Prop)
    (formalObject : ∀ a, perjury a → includesDivineContempt a)
    (gravity : ∀ a, includesDivineContempt a → graveByKind a) :
    ∀ a, perjury a → graveByKind a := fun a h => gravity a (formalObject a h)

/-- II-II.98.4, co.. Aquinas distinguishes the author of a demand from the official who administers it under the rules of office. -/
theorem private_inducement_differs_from_an_official_administering_anothers_request
    {P A : Type}
    (administers originatesDemand : P → A → Prop)
    (official applicant : P)
    (oath : A)
    (office : administers official oath)
    (request : originatesDemand applicant oath)
    (distinct : official ≠ applicant)
    (authorship : ∀ p q a, originatesDemand p a → originatesDemand q a → p = q) :
    administers official oath ∧ ¬ originatesDemand official oath := ⟨office, fun h => distinct (authorship official applicant oath h request)⟩

end Aquinas.PerjuryAndTruth
