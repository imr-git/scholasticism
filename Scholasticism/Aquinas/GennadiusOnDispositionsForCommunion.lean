import Scholasticism.Lombard.FractionSacrificeAndMinisterArguments

namespace Aquinas.GennadiusOnDispositionsForCommunion

/-- III.79.3, co.. Aquinas uses the Gennadius passage as a warrant about a settled intention to sin. Lombard IV.12 also retains the neighboring case of the penitent who has renounced that intention. Having once suffered a fault, retaining a will to it, and present readiness for communion therefore have different extensions. -/
theorem the_burden_on_someone_who_persists_in_wrongdoing_does_not_extend_to_every_penitent_still_experiencing_weakness
    {P : Type}
    (penitent attached : P)
    (weak intends mortal satisfies ready receives burdened : P → Prop)
    (weakness : weak penitent)
    (amended : ¬ intends penitent)
    (noGraveFault : ¬ mortal penitent)
    (repentance : satisfies penitent)
    (counsel : ∀ p, weak p → ¬ intends p → ¬ mortal p → satisfies p → ready p)
    (continuing : intends attached)
    (impediment : ∀ p, intends p → ¬ ready p)
    (eating : receives attached)
    (consequence : ∀ p, receives p → intends p → burdened p) :
    (weak penitent ∧ ready penitent) ∧ (receives attached ∧ burdened attached ∧ ¬ ready attached) ∧ ¬ (∀ p, receives p → ready p) := by
  have comparison := Lombard.persevering_intent_at_reception_increases_the_burden_while_a_penitents_existing_weakness_can_coexist_with_readiness penitent attached weak intends mortal satisfies ready receives burdened weakness amended noGraveFault repentance counsel continuing impediment eating consequence
  exact ⟨⟨weakness,comparison.1⟩,⟨eating,comparison.2.2.1,comparison.2.1⟩,fun h => comparison.2.1 (h _ eating)⟩

end Aquinas.GennadiusOnDispositionsForCommunion
