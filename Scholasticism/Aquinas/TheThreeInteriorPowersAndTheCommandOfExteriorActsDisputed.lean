import Scholasticism.Aquinas.WholeheartedLoveAndItsFulfillmentDisputed
import Scholasticism.Lombard.TwoCommandsAndNeighborArguments

namespace Aquinas.TheThreeInteriorPowersAndTheCommandOfExteriorActsDisputed

/-- II-II.44.5, co. The reported triad and Aquinas's own treatment of outward execution. -/
theorem the_gloss_on_the_three_interior_powers_and_the_obedience_of_exterior_acts_have_distinct_scopes
    {Inner Outer Faculty : Type} (intellect will memory : Faculty)
    (power : Inner → Faculty) (inward : Inner → Prop)
    (executes : Outer → Inner) (outward : Outer → Prop)
    (rangeOfActs : ∀ i, power i = intellect ∨ power i = will ∨ power i = memory)
    (understanding : ∀ i, power i = intellect → inward i)
    (willing : ∀ i, power i = will → inward i)
    (recalling : ∀ i, power i = memory → inward i)
    (obedience : ∀ e, inward (executes e) → outward e) :
    (∀ i, inward i) ∧ (∀ e, outward e) := by
  have inner := (Lombard.referring_the_whole_intellect_will_and_memory_to_god_leaves_no_act_of_these_powers_outside_the_command
    intellect will memory power inward rangeOfActs understanding willing recalling).1
  exact ⟨inner, fun e => obedience e (inner (executes e))⟩

end Aquinas.TheThreeInteriorPowersAndTheCommandOfExteriorActsDisputed
