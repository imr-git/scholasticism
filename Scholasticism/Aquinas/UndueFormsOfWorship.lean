import Scholasticism.Aquinas.SuperstitionAndMeasure

namespace Aquinas.UndueFormsOfWorship

/-- II-II.93.1, co.. Aquinas applies the truth of signification to the temporal meaning of a rite in his reading of Christian fulfillment. -/
theorem a_sign_presenting_a_fulfilled_mystery_as_future_misrepresents_its_time
    {R E : Type}
    (signifiesAsFuture : R → E → Prop)
    (alreadyFulfilled : E → Prop)
    (accuratelyRepresents : R → E → Prop)
    (rite : R)
    (event : E)
    (meaning : signifiesAsFuture rite event)
    (fulfillment : alreadyFulfilled event)
    (temporalTruth : ∀ r e, signifiesAsFuture r e → accuratelyRepresents r e → ¬ alreadyFulfilled e) :
    ¬ accuratelyRepresents rite event := fun h => temporalTruth rite event meaning h fulfillment

/-- II-II.93.2, co.. Even where honor owed exceeds what a human can give, a practice can lack proportion to the end of interior worship. -/
theorem an_outward_observance_can_be_superfluous_relative_to_its_end
    {A : Type}
    (achievesInteriorEnd proportionateToEnd excessiveInAmount : A → Prop)
    (practice : A)
    (exteriorOnly : ¬ achievesInteriorEnd practice)
    (relation : ∀ a, proportionateToEnd a → achievesInteriorEnd a)
    (limited : ¬ excessiveInAmount practice) :
    ¬ proportionateToEnd practice ∧ ¬ excessiveInAmount practice := ⟨fun h => exteriorOnly (relation practice h), limited⟩

end Aquinas.UndueFormsOfWorship
