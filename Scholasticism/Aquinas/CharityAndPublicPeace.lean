import Scholasticism.Aquinas.CharityAndSchism

namespace Aquinas.CharityAndPublicPeace

/-- II-II.40.1, co.. Aquinas treats right intention as a distinct necessary condition in his account of justice in war, excluding a case of vindictiveness even if two other descriptions apply. -/
theorem authority_and_cause_do_not_compensate_for_a_wrong_intention
    {A : Type}
    (publicAuthority justCause rightIntention meetsConditions : A → Prop)
    (caseUnderReview : A)
    (authority : publicAuthority caseUnderReview)
    (cause : justCause caseUnderReview)
    (cruelty : ¬ rightIntention caseUnderReview)
    (moralCondition : ∀ a, meetsConditions a → rightIntention a) :
    publicAuthority caseUnderReview ∧ justCause caseUnderReview ∧ ¬ meetsConditions caseUnderReview := ⟨authority, cause, fun h => cruelty (moralCondition caseUnderReview h)⟩

/-- II-II.40.2, co.. The distinctive office of clerical ministry supplies the premise in Aquinas’s exclusion of bloodshed by clergy. -/
theorem a_role_can_exclude_an_act_on_account_of_its_own_office
    {P A : Type}
    (holdsOffice : P → Prop)
    (incompatibleWithOffice : A → Prop)
    (permittedInOffice : P → A → Prop)
    (minister : P)
    (deed : A)
    (vocation : holdsOffice minister)
    (conflict : incompatibleWithOffice deed)
    (fidelity : ∀ p a, holdsOffice p → permittedInOffice p a → ¬ incompatibleWithOffice a) :
    ¬ permittedInOffice minister deed := fun h => fidelity minister deed vocation h conflict

/-- II-II.40.3, co.. The first branch of the article explicitly preserves truthfulness and fidelity to promises even toward an opponent. -/
theorem a_promise_to_an_opponent_still_binds
    {P : Type}
    (opponent promiseMade pledgeBinds : P → Prop)
    (other : P)
    (opposition : opponent other)
    (agreement : promiseMade other)
    (fidelity : ∀ p, promiseMade p → pledgeBinds p) :
    ∃ p, opponent p ∧ pledgeBinds p := ⟨other, opposition, fidelity other agreement⟩

/-- II-II.40.4, co.. The article’s analogy with healing on a feast distinguishes a necessity-based exception from an unrestricted dispensation. -/
theorem a_necessity_exception_ceases_when_its_condition_ceases
    {S : Type}
    (urgent exceptionApplies : S → Prop)
    (afterNeed : S)
    (cessation : ¬ urgent afterNeed)
    (limited : ∀ s, exceptionApplies s → urgent s) :
    ¬ exceptionApplies afterNeed := fun h => cessation (limited afterNeed h)

end Aquinas.CharityAndPublicPeace
