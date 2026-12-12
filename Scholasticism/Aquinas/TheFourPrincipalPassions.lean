import Scholasticism.Aquinas.MoralPassionOrder

namespace Aquinas.TheFourPrincipalPassions

open Aquinas.MoralPassions Aquinas.MoralPassionOrder

/-- I-II.25.4 arg. 1 and ad 1. The difference between Augustine's desire
and hope is compatible with a single future-good heading. The two lists
can agree about the object here without naming the same passion. -/
theorem replacing_hope_by_desire_can_preserve_the_future_good_heading :
    let futureGood := fun p : Passion => p = .hope ∨ p = .desire
    futureGood (principal .good .future) ∧ futureGood .desire ∧
    principal .good .future ≠ .desire ∧ ¬ (∀ p q, futureGood p → futureGood q → p = q) := by
  dsimp [principal]
  exact ⟨Or.inl rfl, Or.inr rfl, by decide,
    fun all => (by decide : Passion.hope ≠ .desire) (all _ _ (Or.inl rfl) (Or.inr rfl))⟩

/-- I-II.25.4 co., arg. 2 and ad 2. Joy and sorrow are terminal without
restriction. Hope and fear terminate the movement toward a future end.
The inclusion of the latter pair follows only under the qualified sense. -/
theorem the_four_headings_distinguish_repose_from_completion_within_appetitive_movement
    (p : Passion) :
    (∃ v t, principal v t = p) ↔
    (p = .joy ∨ p = .sorrow) ∨ (p = .hope ∨ p = .fear) := by
  rw [principal_four]
  constructor
  · intro h
    rcases h with j | s | future
    · exact Or.inl (Or.inl j)
    · exact Or.inl (Or.inr s)
    · exact Or.inr future
  · intro h
    rcases h with (j | s) | future
    · exact Or.inl j
    · exact Or.inr (Or.inl s)
    · exact Or.inr (Or.inr future)

/-- I-II.25.4 arg. 3 and ad 3. Being a cause or an associated effect
cannot by itself be the test for being a principal passion. The very
links the objector cites join members with different status. -/
theorem the_causal_links_of_daring_and_fear_do_not_determine_the_list_of_principal_passions
    (follows : Passion → Passion → Prop)
    (victory : follows .daring .hope) (defeat : follows .fear .despair) :
    (follows .daring .hope ∧ ¬ (∃ v t, principal v t = .daring)) ∧
    (follows .fear .despair ∧ ¬ (∃ v t, principal v t = .despair)) ∧
    (∃ v t, principal v t = .hope) ∧ (∃ v t, principal v t = .fear) := by
  have noDaring : ¬ (∃ v t, principal v t = .daring) :=
    fun h => (by decide : ¬ (Passion.daring = .joy ∨ Passion.daring = .sorrow ∨
      Passion.daring = .hope ∨ Passion.daring = .fear)) ((principal_four _).mp h)
  have noDespair : ¬ (∃ v t, principal v t = .despair) :=
    fun h => (by decide : ¬ (Passion.despair = .joy ∨ Passion.despair = .sorrow ∨
      Passion.despair = .hope ∨ Passion.despair = .fear)) ((principal_four _).mp h)
  exact ⟨⟨victory, noDaring⟩, ⟨defeat, noDespair⟩, ⟨.good, .future, rfl⟩, ⟨.evil, .future, rfl⟩⟩

/-- I-II.25.4 explains
why an approach to an evil or retreat from a good through a further
consideration is excluded from principal status under that description. -/
theorem an_indirect_direction_and_a_response_dependent_on_it_do_not_supply_a_new_principal_kind
    (indirect secondaryToIndirect principalKind : Passion → Prop)
    (approachEvil : indirect .daring) (recedeGood : indirect .despair) (retaliation : secondaryToIndirect .anger)
    (perSe : ∀ p, principalKind p → ¬ indirect p)
    (terminal : ∀ p, principalKind p → ¬ secondaryToIndirect p) :
    ¬ principalKind .daring ∧ ¬ principalKind .despair ∧ ¬ principalKind .anger :=
  ⟨fun h => perSe _ h approachEvil, fun h => perSe _ h recedeGood, fun h => terminal _ h retaliation⟩

end Aquinas.TheFourPrincipalPassions
