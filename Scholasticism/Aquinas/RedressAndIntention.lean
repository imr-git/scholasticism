import Scholasticism.Aquinas.IngratitudeAndReturn

namespace Aquinas.RedressAndIntention

/-- II-II.108.1, co.. Aquinas distinguishes an aim of correction or justice from taking the wrongdoer’s suffering as the intended end. -/
theorem making_anothers_suffering_the_end_of_redress_conflicts_with_charity
    {A : Type}
    (restsInAnothersSuffering opposedToCharity licit : A → Prop)
    (act : A)
    (purpose : restsInAnothersSuffering act)
    (hatred : ∀ a, restsInAnothersSuffering a → opposedToCharity a)
    (limit : ∀ a, licit a → ¬ opposedToCharity a) :
    ¬ licit act := fun h => limit act h (hatred act purpose)

/-- II-II.108.2, co.. The article treats the perfection of a natural inclination as a distinct office of virtue when its proper measure is observed. -/
theorem the_general_inclination_to_resist_wrong_requires_measure
    {A : Type}
    (resistsInjury measured wellOrderedResponse : A → Prop)
    (response : A)
    (inclination : resistsInjury response)
    (restraint : measured response)
    (perfection : ∀ a, resistsInjury a → measured a → wellOrderedResponse a) :
    wellOrderedResponse response := perfection response inclination restraint

/-- II-II.108.3, co.. Aquinas’s explanation of deterrence assumes that the threatened loss outweighs the expected gain in the agent’s judgment. -/
theorem the_argued_deterrent_effect_depends_on_what_the_agent_values
    {A : Type}
    (effectivelyDeters prefersAvoidingLoss : A → Prop)
    (response : A)
    (condition : ∀ a, effectivelyDeters a → prefersAvoidingLoss a)
    (valuation : ¬ prefersAvoidingLoss response) :
    ¬ effectivelyDeters response := fun h => valuation (condition response h)

/-- II-II.108.4, co.. The article distinguishes punishment strictly understood as a response to fault from hardship considered for a medicinal or probationary end. -/
theorem a_medicinal_hardship_does_not_alone_establish_personal_culpability
    {A : Type}
    (medicinal presupposesOwnFault punitiveInStrictSense : A → Prop)
    (trial : A)
    (beneficialEnd : medicinal trial)
    (innocent : ¬ presupposesOwnFault trial)
    (strict : ∀ a, punitiveInStrictSense a → presupposesOwnFault a) :
    ∃ a, medicinal a ∧ ¬ punitiveInStrictSense a := ⟨trial, beneficialEnd, fun h => innocent (strict trial h)⟩

end Aquinas.RedressAndIntention
