import Scholasticism.Aquinas.PrideAndItsCausality

namespace Aquinas.FirstFaultAndPride

/-- II-II.163.1, co.. Aquinas reads the first disorder as aspiration to spiritual excellence above measure before the exterior action in Genesis. -/
theorem an_inward_disorder_can_precede_the_outward_act_of_disobedience
    {A : Type}
    (inordinateAspiration pride precedes : A → Prop)
    (interiorMotion : A)
    (internal : inordinateAspiration interiorMotion)
    (objectRule : ∀ a, inordinateAspiration a → pride a)
    (sequence : precedes interiorMotion) :
    ∃ a, pride a ∧ precedes a := ⟨interiorMotion, objectRule interiorMotion internal, sequence⟩

/-- II-II.163.2, co.. Aquinas distinguishes the creature’s capacity to participate in a likeness from absolute equality, and analyzes the mode of seeking likeness. -/
theorem imitation_of_god_and_equality_with_god_are_different_senses_of_likeness
    {A : Type}
    (seeksParticipatedLikeness demandsAbsoluteEquality : A → Prop)
    (aspiration : A)
    (imitation : seeksParticipatedLikeness aspiration)
    (limit : ¬ demandsAbsoluteEquality aspiration) :
    ¬ (∀ a, seeksParticipatedLikeness a → demandsAbsoluteEquality a) := fun h => limit (h aspiration imitation)

/-- II-II.163.3, co.. The condition of original innocence aggravates the offense in the article’s reading while other kinds can have greater gravity. -/
theorem exceptional_gravity_by_circumstance_does_not_imply_maximum_gravity_by_kind
    {A : Type}
    (maximalByCircumstance maximalByKind : A → Prop)
    (firstFault : A)
    (status : maximalByCircumstance firstFault)
    (ordering : ¬ maximalByKind firstFault) :
    ¬ (∀ a, maximalByCircumstance a → maximalByKind a) := fun h => ordering (h firstFault status)

/-- II-II.163.4, co.. Aquinas gives both first parents the same kind of pride and then compares circumstances and particular motives separately. -/
theorem a_common_kind_of_fault_does_not_fix_every_comparison_of_persons
    {A K : Type}
    (kind : A → K)
    (graverUnderOneAspect : A → A → Prop)
    (first second : A)
    (shared : kind first = kind second)
    (asymmetric : graverUnderOneAspect first second)
    (noTie : ∀ a, ¬ graverUnderOneAspect a a) :
    kind first = kind second ∧ first ≠ second := ⟨shared, fun h => noTie second (h ▸ asymmetric)⟩

end Aquinas.FirstFaultAndPride
