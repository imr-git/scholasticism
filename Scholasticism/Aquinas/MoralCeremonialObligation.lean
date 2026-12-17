import Scholasticism.Aquinas.MoralRitualReasons

namespace Aquinas.MoralCeremonialObligation

/-- I-II.103.1. A particular outward mode of worship before Moses can be ceremonial without yet being a prescription of the Mosaic law. -/
theorem worship_can_precede_ceremonial_legislation
    {R : Type}
    (worship prescribedByMoses mosaicPrecept : R → Prop)
    (rite : R)
    (devotion : worship rite)
    (priority : ¬ prescribedByMoses rite)
    (enactment : ∀ x, mosaicPrecept x → prescribedByMoses x) :
    worship rite ∧ ¬ mosaicPrecept rite := ⟨devotion, fun h => priority (enactment rite h)⟩

/-- I-II.103.2. A legal rite can remove the legal impediment to worship without conferring inward grace by its own efficacy. -/
theorem ritual_cleansing_and_the_remission_of_guilt_are_distinct
    {R : Type}
    (removesImpediment admitsToWorship confersGrace justifiesByOwnPower : R → Prop)
    (rite : R)
    (cleansing : removesImpediment rite)
    (cult : ∀ x, removesImpediment x → admitsToWorship x)
    (limitation : ¬ confersGrace rite)
    (efficacy : ∀ x, justifiesByOwnPower x → confersGrace x) :
    admitsToWorship rite ∧ ¬ justifiesByOwnPower rite := ⟨cult rite cleansing, fun h => limitation (efficacy rite h)⟩

/-- I-II.103.3. Aquinas’s account of exterior worship requires its temporal content to accord with the object of present faith. -/
theorem a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled
    {R : Type}
    (professesStillFuture appropriateAfterFulfillment : R → Prop)
    (rite : R)
    (content : professesStillFuture rite)
    (truth : ∀ x, appropriateAfterFulfillment x → ¬ professesStillFuture x) :
    ¬ appropriateAfterFulfillment rite := fun h => truth rite h content

/-- I-II.103.4. A deed professing a future fulfillment conflicts with faith in its already accomplished reality when used with that signification. -/
theorem ritual_profession_can_be_assessed_for_truth
    {R : Type}
    (assertsFuture fulfilled incompatible falseProfession : R → Prop)
    (rite : R)
    (profession : assertsFuture rite)
    (datum : fulfilled rite)
    (timeOrder : ∀ x, assertsFuture x → fulfilled x → incompatible x)
    (sign : ∀ x, incompatible x → falseProfession x) :
    falseProfession rite := sign rite (timeOrder rite profession datum)

end Aquinas.MoralCeremonialObligation
