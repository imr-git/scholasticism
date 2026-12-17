import Scholasticism.Aquinas.GratitudeAndBenefit

namespace Aquinas.IngratitudeAndReturn

/-- II-II.107.1, co.. The debt is one of moral honesty, so its culpable violation opposes a virtue. -/
theorem a_violation_of_the_debt_of_gratitude_can_be_a_moral_fault
    {A : Type}
    (violatesGratitude opposesVirtue moralFault : A → Prop)
    (debt : ∀ a, violatesGratitude a → opposesVirtue a)
    (fault : ∀ a, opposesVirtue a → moralFault a) :
    ∀ a, violatesGratitude a → moralFault a := fun a h => fault a (debt a h)

/-- II-II.107.2, co.. Aquinas orders recognition of a benefit, acknowledgment in thanksgiving and a fitting return according to ability. -/
theorem failure_of_recognition_undermines_grateful_praise_and_return
    {P : Type}
    (recognizes givesThanks returnsGratefully : P → Prop)
    (person : P)
    (praise : ∀ p, givesThanks p → recognizes p)
    (returnAct : ∀ p, returnsGratefully p → recognizes p)
    (omission : ¬ recognizes person) :
    ¬ givesThanks person ∧ ¬ returnsGratefully person := ⟨fun h => omission (praise person h), fun h => omission (returnAct person h)⟩

/-- II-II.107.3, co.. Aquinas distinguishes a simple omission of liberality from the contempt or serious wrong that can make ingratitude grave. -/
theorem failure_of_a_further_return_need_not_express_contempt
    {A : Type}
    (omittedReturn contemptuous graveByContempt : A → Prop)
    (omission : A)
    (missed : omittedReturn omission)
    (noContempt : ¬ contemptuous omission)
    (ground : ∀ a, graveByContempt a → contemptuous a) :
    ¬ (∀ a, omittedReturn a → graveByContempt a) := fun h => noContempt (ground omission (h omission missed))

/-- II-II.107.4, co.. Seneca’s observation supplies the case of a grateful beneficiary who still lacks an opportunity to return the gift. -/
theorem the_absence_of_a_return_cannot_alone_establish_ingratitude
    {P : Type}
    (grateful opportunity hasReturned : P → Prop)
    (recipient : P)
    (disposition : grateful recipient)
    (obstacle : ¬ opportunity recipient)
    (occasion : ∀ p, hasReturned p → opportunity p) :
    ∃ p, grateful p ∧ ¬ hasReturned p := ⟨recipient, disposition, fun h => obstacle (occasion recipient h)⟩

end Aquinas.IngratitudeAndReturn
