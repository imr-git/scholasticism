/-! Two regress arguments about the intrinsic constitution of being and unity. -/

namespace Suarez

/-- A well-founded order of intrinsic constituents contains a member with no
    earlier member of any given inhabited class. Well-foundedness is the
    philosophical premise excluding an infinite regress of constitution. -/
private theorem terminal_constituent {α : Type u} (earlier : α → α → Prop)
    (order : WellFounded earlier) (ofKind : α → Prop) {start : α}
    (member : ofKind start) :
    ∃ x, ofKind x ∧ ¬ ∃ y, earlier y x ∧ ofKind y := by
  apply order.induction start (C := fun x => ofKind x →
    ∃ t, ofKind t ∧ ¬ ∃ y, earlier y t ∧ ofKind y) _ member
  intro x smaller hx
  by_cases h : ∃ y, earlier y x ∧ ofKind y
  · obtain ⟨y, hy, memberY⟩ := h
    exact smaller y hy memberY
  · exact ⟨x, hx, h⟩

/-- DM II.3 §8. Removing a contracting mode would still have to leave a
    determinate real entity. If every determination required a real component
    for common being, resolution into such components could never terminate.
    The parity premise applies the same demand to each determinate entity. -/
theorem no_distinct_component_required_for_being {α : Type u}
    (part : α → α → Prop) (order : WellFounded part) (determinate : α → Prop)
    (substance : α) (actual : determinate substance) (splitRequired : Prop)
    (parity : splitRequired → ∀ x, determinate x → ∃ y, part y x ∧ determinate y) :
    ¬ splitRequired := by
  obtain ⟨x, hx, last⟩ := terminal_constituent part order determinate actual
  exact fun h => last (parity h x hx)

/-- DM IV.1 §§8–12. Any added positive unifier would itself be a being.
    The account must therefore admit a being whose unity needs no such
    unifier. Uniformly requiring the addition for every being is untenable. -/
theorem unity_without_a_further_positive_unifier {α : Type u}
    (unifies : α → α → Prop) (order : WellFounded unifies) (realBeing : α → Prop)
    {a : α} (existsBeing : realBeing a)
    (positive : ∀ u x, unifies u x → realBeing u) :
    ∃ x, realBeing x ∧ ¬ ∃ u, unifies u x := by
  obtain ⟨x, hx, last⟩ := terminal_constituent unifies order realBeing existsBeing
  refine ⟨x, hx, ?_⟩
  rintro ⟨u, hu⟩
  exact last ⟨u, hu, positive u x hu⟩

end Suarez
