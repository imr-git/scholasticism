import Scholasticism.Lombard.TwoWillsAndMeritArguments
import Scholasticism.Aquinas.TertiaConception

namespace Aquinas.TheHammeredLampstandAndTheBeginningOfMerit

/-- III.34.3, s. c.. The gloss on Exodus and Lombard III.18 c.2 distinguish the virtue of Christ’s soul from bodily glorification and growth of his members. Aquinas supplies a further counterfactual: an initially nonmeritorious soul coming later to merit would have grown in the relevant respect. The conclusion depends on that further premise. -/
theorem gregorys_distinction_between_three_kinds_of_growth_rules_out_a_delayed_first_merit_under_aquinass_counterfactual
    {T : Type}
    (first later : T)
    (bodily members degree : T → Nat)
    (fullness : Nat)
    (merits : T → Prop)
    (body : bodily first < bodily later)
    (church : members first < members later)
    (perfect : degree first = fullness)
    (bound : ∀ t, degree t ≤ fullness)
    (noLoss : degree first ≤ degree later)
    (gap : ¬ merits first → degree first < degree later) :
    (bodily first < bodily later ∧ members first < members later) ∧ merits first := by
  have comparison := Lombard.the_hammered_lampstand_allows_bodily_and_ecclesial_progress_while_the_virtue_of_christs_soul_is_already_full first later bodily members degree fullness body church perfect bound noLoss
  exact ⟨comparison.1,Classical.byContradiction (fun absent => (Nat.ne_of_lt (gap absent)) comparison.2.1)⟩

end Aquinas.TheHammeredLampstandAndTheBeginningOfMerit
