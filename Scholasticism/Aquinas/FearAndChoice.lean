import Scholasticism.Aquinas.MartyrdomAndWitness

namespace Aquinas.FearAndChoice

/-- II-II.125.1, co.. The order and measure of fear determine whether it conflicts with reason. -/
theorem fear_fitting_a_reasoned_order_of_avoidance_need_not_be_disordered
    {A : Type}
    (fittingFear feared disordered : A → Prop)
    (prudentialCaution : A)
    (fear : feared prudentialCaution)
    (order : fittingFear prudentialCaution)
    (reason : ∀ a, fittingFear a → ¬ disordered a) :
    ∃ a, feared a ∧ ¬ disordered a := ⟨prudentialCaution, fear, reason prudentialCaution order⟩

/-- II-II.125.2, co.. Because fear follows love across many objects, some fears concern matters outside fortitude’s proper mortal dangers. -/
theorem fear_has_a_broader_extension_than_cowardice_properly_opposed_to_fortitude
    {A : Type}
    (fear concernsMortalDanger cowardiceProper : A → Prop)
    (otherFear : A)
    (passion : fear otherFear)
    (differentObject : ¬ concernsMortalDanger otherFear)
    (matter : ∀ a, cowardiceProper a → concernsMortalDanger a) :
    ∃ a, fear a ∧ ¬ cowardiceProper a := ⟨otherFear, passion, fun h => differentObject (matter otherFear h)⟩

/-- II-II.125.3, co.. The source distinguishes the movement of sensitive appetite from consenting to violate a divine command through fear. -/
theorem unconsented_fear_is_distinguished_from_a_grave_deliberate_choice
    {A : Type}
    (sensoryFear deliberateConsent graveThroughConsent : A → Prop)
    (movement : A)
    (passion : sensoryFear movement)
    (involuntary : ¬ deliberateConsent movement)
    (requirement : ∀ a, graveThroughConsent a → deliberateConsent a) :
    ∃ a, sensoryFear a ∧ ¬ graveThroughConsent a := ⟨movement, passion, fun h => involuntary (requirement movement h)⟩

/-- II-II.125.4, co.. Aquinas’s example of losing property to preserve life appeals to a comparison of evils and the order of reason. -/
theorem accepting_a_lesser_loss_to_avoid_a_graver_evil_can_be_rational
    {E : Type}
    (worseThan : E → E → Prop)
    (reasonableToPreferLossOf : E → E → Prop)
    (death propertyLoss : E)
    (order : worseThan death propertyLoss)
    (preference : ∀ a c, worseThan a c → reasonableToPreferLossOf c a) :
    reasonableToPreferLossOf propertyLoss death := preference death propertyLoss order

end Aquinas.FearAndChoice
