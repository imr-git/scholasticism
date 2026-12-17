/-! Arguments from Suárez, Disputation 7. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 7.1 §§4–5, 16–20. Suárez allows a particular quantity to exist after it ceases to belong to its
    subject. The quantity and its being borne by that subject must then differ. Yet this way of
    belonging cannot itself exist independently of a bearer. The example gives a distinction weaker
    than mutual independence. -/
theorem a_mode_is_distinct_from_its_bearer
    {α : Type u}
    (quantity inherence : α)
    (persists existsInItsOwnRight mode : α → Prop)
    (separation : persists quantity ∧ ¬ persists inherence)
    (asMode : mode inherence)
    (dependence : ∀ m, mode m → ¬ existsInItsOwnRight m)
    : inherence ≠ quantity ∧ ¬ existsInItsOwnRight inherence := by
  exact ⟨fun h => separation.2 (h ▸ separation.1), dependence _ asMode⟩

/-- DM 7.2 §§2–3, 6–10, 24–28. A circumstance where one item exists without another establishes their
    nonidentity. If each can exist without the other under direct divine conservation, the case for
    treating them as distinct things is stronger. One-way separation allows essential dependence in
    the other direction. -/
theorem signs_of_distinction
    {α : Type u} {β : Type v}
    (bearer mode : α)
    (occurs : α → β → Prop)
    (alone : β)
    (bearerWithoutMode : occurs bearer alone ∧ ¬ occurs mode alone)
    (essentialDependence : ∀ w, occurs mode w → occurs bearer w)
    : bearer ≠ mode ∧ ¬ (∃ w, occurs mode w ∧ ¬ occurs bearer w) := by
  constructor
  · intro h
    exact bearerWithoutMode.2 (h ▸ bearerWithoutMode.1)
  · rintro ⟨w, hm, hb⟩
    exact hb (essentialDependence w hm)

/-- DM 7.2 §§6–10, 24–26. Suppose each of two items can be sustained directly in circumstances where the
    other is absent. If one were essentially a way the other exists, it would require that bearer in
    every such circumstance. Mutual separation rules out both directions of that dependence while
    allowing dependence on a third thing. -/
theorem mutual_separation_excludes_modal_dependence
    {α : Type u} {β : Type v}
    (a b : α)
    (occurs : α → β → Prop)
    (isDependentModeOf : α → α → Prop)
    (conservation : (∃ w, occurs a w ∧ ¬ occurs b w) ∧ (∃ w, occurs b w ∧ ¬ occurs a w))
    (dependence : ∀ m t w, isDependentModeOf m t → occurs m w → occurs t w)
    : a ≠ b ∧ ¬ isDependentModeOf a b ∧ ¬ isDependentModeOf b a := by
  obtain ⟨⟨v, av, bv⟩, ⟨w, bw, aw⟩⟩ := conservation
  exact ⟨fun h => bv (h ▸ av), fun h => bv (dependence _ _ _ h av), fun h => aw (dependence _ _ _ h bw)⟩

/-- DM 7.3 §§2–8. If two finite subjects are each the same as a third in a fixed respect, they are the
    same as each other in that respect. Other conceptual differences can remain. Suárez qualifies
    the theological application because divine persons can share an essence while standing in
    opposed relations. -/
theorem identity_in_the_same_respect
    {α : Type u} {β : Type v}
    (a b c : α)
    (valueInRespect : α → β)
    (firstIdentity : valueInRespect a = valueInRespect c)
    (secondIdentity : valueInRespect b = valueInRespect c)
    : valueInRespect a = valueInRespect b := by
  exact firstIdentity.trans secondIdentity.symm

end Suarez
