import Scholasticism.Aquinas.PrudenceInCommunities

namespace Aquinas.PrudenceCounselAndJudgment

/-- II-II.51.1, co.. The habitual capacity to deliberate well is counted a virtue under the criterion that it makes both its bearer and the corresponding work good. -/
theorem sound_counsel_qualifies_the_person_and_the_act_of_inquiry
    {H A : Type}
    (goodInquiry : A → Prop)
    (gives : H → A → Prop)
    (goodAtCounsel : H → Prop)
    (habit : H)
    (inquiry : A)
    (act : goodInquiry inquiry)
    (principle : gives habit inquiry)
    (settled : ∀ h a, gives h a → goodInquiry a → goodAtCounsel h) :
    goodAtCounsel habit := settled habit inquiry principle act

/-- II-II.51.2, co.. The office of finding suitable options can be distinguished from directing the execution of a judgment. -/
theorem counsel_and_command_have_distinct_proper_acts
    {V A : Type}
    (properAct : V → A)
    (goodCounsel prudence : V)
    (search command : A)
    (counselling : properAct goodCounsel = search)
    (applying : properAct prudence = command)
    (offices : search ≠ command) :
    goodCounsel ≠ prudence := fun h => offices (counselling.symm.trans ((congrArg properAct h).trans applying))

/-- II-II.51.3, co.. An agent may investigate a case well yet fail to judge the outcome soundly, the distinction underlying synesis. -/
theorem finding_candidates_and_judging_between_them_can_come_apart
    {P : Type}
    (counselsWell judgesWell : P → Prop)
    (person : P)
    (inquiry : counselsWell person)
    (decision : ¬ judgesWell person) :
    ¬ (∀ p, counselsWell p → judgesWell p) := fun h => decision (h person inquiry)

/-- II-II.51.4, co.. A case in which the ordinary rule would defeat its governing purpose distinguishes gnome from judgment under the ordinary rule. -/
theorem an_exceptional_case_can_require_a_rule_higher_than_the_ordinary_one
    {C : Type}
    (commonRuleApproves higherRuleApproves : C → Prop)
    (exceptional : C)
    (usualPractice : commonRuleApproves exceptional)
    (higherReason : ¬ higherRuleApproves exceptional) :
    ¬ (∀ c, commonRuleApproves c → higherRuleApproves c) := fun h => higherReason (h exceptional usualPractice)

end Aquinas.PrudenceCounselAndJudgment
