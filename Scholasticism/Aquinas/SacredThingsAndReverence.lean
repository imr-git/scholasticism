import Scholasticism.Aquinas.PerjuryAndTruth

namespace Aquinas.SacredThingsAndReverence

/-- II-II.99.1, co.. Aquinas argues from dedication to a sacred character and from that character to a relation of honor. -/
theorem dedication_to_divine_worship_grounds_the_reverence_due_a_sacred_thing
    {G : Type}
    (assignedToWorship sacred owedReverence : G → Prop)
    (vessel : G)
    (dedication : assignedToWorship vessel)
    (endOfUse : ∀ g, assignedToWorship g → sacred g)
    (relation : ∀ g, sacred g → owedReverence g) :
    owedReverence vessel := relation vessel (endOfUse vessel dedication)

/-- II-II.99.2, co.. The act’s material description can be shared while violation of something sacred supplies a further moral specification. -/
theorem a_formal_ground_of_irreverence_can_distinguish_similar_material_acts
    {A D : Type}
    (materialDescription : A → D)
    (violatesSacred : A → Prop)
    (sacredCase ordinaryCase : A)
    (sameMaterial : materialDescription sacredCase = materialDescription ordinaryCase)
    (religiousAspect : violatesSacred sacredCase)
    (ordinary : ¬ violatesSacred ordinaryCase) :
    ¬ (∀ a c, materialDescription a = materialDescription c → (violatesSacred a ↔ violatesSacred c)) := fun h => ordinary ((h sacredCase ordinaryCase sameMaterial).1 religiousAspect)

/-- II-II.99.3, co.. Within one class Aquinas orders cases by the dignity of what is dishonored, giving priority to the Eucharist among sacred things. -/
theorem the_comparison_of_sacrileges_tracks_the_dignity_of_the_sacred_objects
    {G A : Type}
    (objectViolated : A → G)
    (greaterDignity : G → G → Prop)
    (graver : A → A → Prop)
    (eucharisticCase vesselCase : A)
    (ranking : greaterDignity (objectViolated eucharisticCase) (objectViolated vesselCase))
    (measure : ∀ a c, greaterDignity (objectViolated a) (objectViolated c) → graver a c) :
    graver eucharisticCase vesselCase := measure eucharisticCase vesselCase ranking

/-- II-II.99.4, co.. Exclusion from sacred things can correspond to an offense while failing to deter someone indifferent to their loss. -/
theorem a_corresponding_sanction_can_lack_a_deterrent_effect
    {A : Type}
    (correspondsToOffense valuedByOffender detersThroughLoss : A → Prop)
    (exclusion : A)
    (correspondence : correspondsToOffense exclusion)
    (indifference : ¬ valuedByOffender exclusion)
    (effect : ∀ a, detersThroughLoss a → valuedByOffender a) :
    ∃ a, correspondsToOffense a ∧ ¬ detersThroughLoss a := ⟨exclusion, correspondence, fun h => indifference (effect exclusion h)⟩

end Aquinas.SacredThingsAndReverence
