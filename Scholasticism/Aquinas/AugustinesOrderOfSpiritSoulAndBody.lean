import Scholasticism.Aquinas.OrderOfAssumption
import Scholasticism.Lombard.AssumptionAndCompleteHumanityArguments

namespace Aquinas.AugustinesOrderOfSpiritSoulAndBody

open Aquinas.OrderOfAssumption

/-- III.6.2 s.c., with the first reply and Sent. III.2 c.2. Augustine names
    two relations of assumption. Lombard identifies the higher and lower
    powers as belonging to one soul. Aquinas distinguishes them by operation. -/
theorem augustines_two_mediations_can_hold_in_one_soul_whose_intellectual_and_sensory_operations_differ
    {Soul Body : Type} (flesh : Body) (bearer : Power → Soul)
    (takesSoulThrough : Power → Soul → Prop) (takesBodyThrough : Soul → Body → Prop)
    (oneSoul : bearer .intellect = bearer .sense)
    (spirit : takesSoulThrough .intellect (bearer .intellect))
    (soul : takesBodyThrough (bearer .sense) flesh) :
    (∃ s, takesSoulThrough .intellect s ∧ takesBodyThrough s flesh) ∧
    (∃ reaches : Power → Prop,
      reaches .intellect ∧ ¬ reaches .sense ∧
      ¬ (∀ x y, bearer x = bearer y → (reaches x ↔ reaches y))) ∧
    ¬ (∀ x y, x ≠ y → bearer x ≠ bearer y) := by
  obtain ⟨_, reaches, _, knowing, sensing, _⟩ := a_single_soul_has_distinguishable_powers
  have powers :=
    Lombard.the_spirit_and_the_lower_soul_can_differ_in_their_operations_while_belonging_to_one_and_the_same_soul
      Power.intellect Power.sense bearer reaches oneSoul knowing sensing
  exact ⟨⟨bearer .sense, oneSoul ▸ spirit, soul⟩,
    ⟨reaches, knowing, sensing, powers.2.1⟩, powers.2.2⟩

end Aquinas.AugustinesOrderOfSpiritSoulAndBody
