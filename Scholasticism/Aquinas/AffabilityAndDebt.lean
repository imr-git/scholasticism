import Scholasticism.Aquinas.UnderstatementAndTruth

namespace Aquinas.AffabilityAndDebt

/-- II-II.114.1, co.. The claim to a distinct virtue of affability rests on an order proper to daily dealings with others. -/
theorem fitting_speech_and_conduct_supply_a_distinctive_social_good
    {A : Type}
    (fitsCompany ordersCommonLife goodAsInteraction : A → Prop)
    (exchange : A)
    (fitting : fitsCompany exchange)
    (order : ∀ a, fitsCompany a → ordersCommonLife a)
    (good : ∀ a, ordersCommonLife a → goodAsInteraction a) :
    goodAsInteraction exchange := good exchange (order exchange fitting)

/-- II-II.114.2, co.. Affability belongs among virtues allied to justice through a debt of honesty directed toward another. -/
theorem courtesy_can_be_owed_without_a_legal_duty_or_a_prior_benefit
    {A : Type}
    (dueByHonesty legallyOwed returnsPriorFavor : A → Prop)
    (greeting : A)
    (civility : dueByHonesty greeting)
    (freeEncounter : ¬ legallyOwed greeting ∧ ¬ returnsPriorFavor greeting) :
    ∃ a, dueByHonesty a ∧ ¬ legallyOwed a ∧ ¬ returnsPriorFavor a := ⟨greeting, civility, freeEncounter⟩

end Aquinas.AffabilityAndDebt
