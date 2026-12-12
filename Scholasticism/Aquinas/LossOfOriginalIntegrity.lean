import Scholasticism.Aquinas.FirstFaultAndPride

namespace Aquinas.LossOfOriginalIntegrity

/-- II-II.164.1, co.. Aquinas presupposes original integrity as a gift preserving the body and lower powers under the soul’s order. -/
theorem loss_of_a_preternatural_gift_can_explain_the_loss_of_its_effect_under_an_explicit_dependency
    {P : Type}
    (retainsIntegrity retainsOriginalProtection : P → Prop)
    (fallen : P)
    (loss : ¬ retainsIntegrity fallen)
    (dependence : ∀ p, retainsOriginalProtection p → retainsIntegrity p) :
    ¬ retainsOriginalProtection fallen := fun h => loss (dependence fallen h)

/-- II-II.164.2, co.. In Aquinas’s interpretation of expulsion from Eden, access to the earthly paradise belonged to the lost state of innocence. -/
theorem loss_of_a_state_can_remove_an_entitlement_annexed_to_it
    {P : Type}
    (retainsInnocence retainsGardenPrivilege : P → Prop)
    (firstParents : P)
    (change : ¬ retainsInnocence firstParents)
    (privilege : ∀ p, retainsGardenPrivilege p → retainsInnocence p) :
    ¬ retainsGardenPrivilege firstParents := fun h => change (privilege firstParents h)

end Aquinas.LossOfOriginalIntegrity
