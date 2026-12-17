import Scholasticism.Aquinas.MoralDelight

namespace Aquinas.TheTimeOfEnjoymentAndItsPossession

/-- I-II.31.2 s.c., co., ad 2. A complete act can last through time
in virtue of a changeable possession. The sense of being temporal in
the conclusion is therefore decisive. -/
theorem duration_through_a_changing_possession_does_not_make_the_delight_successive_in_its_definition
    {A : Type} (d : A) (atTerm successive intrinsic varies incidental : A → Prop)
    (attained : atTerm d) (complete : ∀ a, atTerm a → ¬ successive a)
    (time : ∀ a, intrinsic a → successive a) (changeable : varies d)
    (subjectToTime : ∀ a, varies a → incidental a) :
    incidental d ∧ ¬ intrinsic d ∧ ¬ (∀ a, incidental a → intrinsic a) := by
  have limit := Aquinas.MoralDelight.delight_at_a_terminus_is_not_successive_in_itself
    atTerm successive intrinsic d attained complete time
  have duration := subjectToTime d changeable
  exact ⟨duration, limit, fun all => limit (all d duration)⟩

/-- I-II.31.2 co. and Cajetan ad loc. Fix the object and let possession
change. A constant object alone cannot make its possession immutable.
Conversely stable possession makes the enjoyment in this model invariant. -/
theorem constancy_of_an_object_and_constancy_of_its_possession_are_distinct_conditions :
    (∃ (object : Bool → Nat) (possessed enjoyed : Bool → Prop),
      object false = object true ∧ (∀ t, enjoyed t ↔ possessed t) ∧ ¬ enjoyed false ∧ enjoyed true) ∧
    (∀ possessed enjoyed : Bool → Prop, (∀ t, enjoyed t ↔ possessed t) →
      (possessed false ↔ possessed true) → (enjoyed false ↔ enjoyed true)) := by
  refine ⟨⟨fun _ => 1, fun t => t = true, fun t => t = true, rfl, fun _ => Iff.rfl, by decide, rfl⟩,
    fun _ _ condition stable => ?_⟩
  exact (condition false).trans (stable.trans (condition true).symm)

/-- I-II.31.2 arg. 1 and 3, ad 1 and 3. Appetite approaching an
unattained good and its repose in a good already had can belong to one
genus while differing in intrinsic succession. This prevents distribution
of an attribute of some passions over them all. -/
theorem an_approach_and_a_completed_appetitive_act_can_share_a_genus_but_differ_in_succession
    {A : Type} (approach delight : A) (passion successive : A → Prop)
    (related : passion approach ∧ passion delight)
    (stages : successive approach) (complete : ¬ successive delight) :
    approach ≠ delight ∧ (∃ a, passion a ∧ successive a) ∧
      (∃ a, passion a ∧ ¬ successive a) ∧ ¬ (∀ a, passion a → successive a) := by
  exact ⟨fun eq => complete (eq ▸ stages), ⟨approach, related.1, stages⟩,
    ⟨delight, related.2, complete⟩, fun all => complete (all delight related.2)⟩

/-- I-II.31.2 co., ad 2. To be long-lasting does not require an
incomplete act gradually assembled from parts. The possession can sustain
a complete act on each of several occasions and can subsequently cease. -/
theorem a_complete_delight_can_persist_for_a_measured_interval_and_then_cease
    (last : Nat) :
    ∃ completeAt : Nat → Prop, (∀ t, t ≤ last → completeAt t) ∧
      completeAt 0 ∧ completeAt last ∧ ¬ completeAt (last + 1) := by
  exact ⟨fun t => t ≤ last, fun _ h => h, Nat.zero_le _, Nat.le_refl _, Nat.not_succ_le_self _⟩

/-- I-II.31.2 co. A wholly immutable possession excludes accidental
temporality as well. This conclusion requires the possession, and not
only the object considered apart from its possessor, to be unchangeable. -/
theorem a_complete_act_with_wholly_immutable_possession_excludes_both_ways_of_being_temporal
    {A : Type} (d : A) (atTerm successive intrinsic varies incidental inTime : A → Prop)
    (attained : atTerm d) (complete : ∀ a, atTerm a → ¬ successive a)
    (time : ∀ a, intrinsic a → successive a) (immutable : ¬ varies d)
    (indirect : ∀ a, incidental a → varies a) (division : ∀ a, inTime a → intrinsic a ∨ incidental a) :
    ¬ intrinsic d ∧ ¬ incidental d ∧ ¬ inTime d := by
  have direct := Aquinas.MoralDelight.delight_at_a_terminus_is_not_successive_in_itself
    atTerm successive intrinsic d attained complete time
  have stable : ¬ incidental d := fun h => immutable (indirect d h)
  exact ⟨direct, stable, fun h => (division d h).elim direct stable⟩

end Aquinas.TheTimeOfEnjoymentAndItsPossession
