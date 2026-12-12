import Scholasticism.Suarez.IntegratedWorld
import Scholasticism.Suarez.PossibleEssence
import Scholasticism.Suarez.Substances28

namespace Suarez.Integrated

variable {α : Type u} {W : World α}

/-- A circumstance can contain something capable of being produced without containing a production of
    it. When a production does occur, the first argument identifies the producer and the second
    identifies the product. -/
structure BeingLaws (W : World α) : Prop where
  scope : ScopeTests W.subject
  catalogue : ∃ p, Adequate W.inScope (W.subject.covers p)
  actual_real : ∀ x, W.existsHere x → W.canExist x
  producible_real : ∀ x, W.producible x → W.canExist x
  intelligible_as_possible : ∀ x, W.producible x → W.conceivedAsPossible x
  reason_only : ∀ x, W.isThoughtConstruct x → ¬ W.canExist x
  source_actual : W.existsHere W.god
  source_unproducible : ¬ W.producible W.god
  actual_creature_has_cause : ∀ x, W.existsHere x → x ≠ W.god → ∃ a, W.produces a x
  production : ∀ a x, W.produces a x → W.existsHere x ∧ W.producible x

def BeingLaws.senses (L : BeingLaws W) : SensesOfBeing α where
  hasRealEssence := W.canExist
  actuallyExists := W.existsHere
  actual_has_essence := L.actual_real

/-- XXVIII.1 §§3–8, 13–17 and XXVIII.2 §7. Among things that actually exist, a thing that can be
    produced has a producer. Restricting the domain to actual things matters to the argument. -/
theorem actual_being_by_origin (L : BeingLaws W) {x : α} (actual : W.existsHere x) :
    (W.producible x ↔ ∃ a, W.produces a x) ∧
    ((x = W.god) ↔ ¬ (∃ a, W.produces a x)) ∧
    (W.producible x ∨ x = W.god) ∧ ¬ (W.producible x ∧ x = W.god) := by
  have received : W.producible x ↔ ∃ a, W.produces a x := by
    constructor
    · intro can
      exact L.actual_creature_has_cause x actual (fun eq => L.source_unproducible (eq ▸ can))
    · exact fun ⟨a, made⟩ => (L.production a x made).2
  have independent : x = W.god ↔ ¬ (∃ a, W.produces a x) := by
    constructor
    · intro eq
      cases eq
      exact fun ⟨a, made⟩ => L.source_unproducible (L.production a W.god made).2
    · intro noCause
      apply Classical.byContradiction
      exact fun other => noCause (L.actual_creature_has_cause x actual other)
  exact ⟨received, independent, DMXXVIII.exhaustive_in_substantial_perfection
    W.producible (fun y => y = W.god) (fun y a => W.produces a y) x received independent⟩

/-- I.1 §26, II.4 §§3–5, 9–12 and XXXI.2 §§1–4. Consider something that can be produced but currently
    has no producer. The argument puts it in scope and classifies it as merely possible. -/
theorem unproduced_producible_in_world (L : BeingLaws W) {x : α}
    (can : W.producible x) (unproduced : ¬ ∃ a, W.produces a x) :
    W.inScope x ∧ W.merelyPossible x ∧ W.conceivedAsPossible x ∧
    ¬ W.isThoughtConstruct x ∧ x ≠ W.god ∧ ¬ Adequate W.inScope W.existsHere := by
  have other : x ≠ W.god := fun eq => L.source_unproducible (eq ▸ can)
  obtain ⟨direct, potential, intelligible, realKind⟩ :=
    unproduced_creature_in_scope_of_tests W.subject L.senses L.scope L.catalogue (fun _ => Iff.rfl)
      W.producible W.conceivedAsPossible (fun y a => W.produces a y) x
      (fun actual => (actual_being_by_origin L actual).1.mp can) unproduced can
      (L.intelligible_as_possible x) (L.producible_real x) (L.reason_only x)
  have scope : Adequate W.inScope W.canExist := real_being_adequate_of_tests L.scope L.catalogue
  exact ⟨direct, potential, intelligible, realKind, other,
    actual_existence_too_narrow L.senses W.inScope scope potential⟩

/-- Lacking a producer here is insufficient for causal independence. A merely possible tree has no
    actual producer in the circumstance under discussion. -/
theorem nonactual_producible_limits_aseity_test (L : BeingLaws W) {x : α}
    (can : W.producible x) (notActual : ¬ W.existsHere x) :
    W.inScope x ∧ W.merelyPossible x ∧ ¬ (∃ a, W.produces a x) ∧
    ¬ (∀ y, W.canExist y → (¬ ∃ a, W.produces a y) → y = W.god) := by
  have unproduced : ¬ ∃ a, W.produces a x :=
    fun ⟨a, made⟩ => notActual (L.production a x made).1
  obtain ⟨direct, potential, _, _, other, _⟩ := unproduced_producible_in_world L can unproduced
  exact ⟨direct, potential, unproduced, fun criterion => other (criterion x potential.1 unproduced)⟩

/-- A topic capable of existence is the first source, has an actual producer, or is merely possible.
    Classifying a merely possible topic as something creatable requires an additional premise
    about its capacity to be produced. -/
theorem nominal_being_by_origin_or_potential (L : BeingLaws W) (x : α) :
    W.canExist x ↔ x = W.god ∨ (∃ a, W.produces a x) ∨ W.merelyPossible x := by
  constructor
  · intro real
    cases (actual_or_potential L.senses x).mp real with
    | inl actual =>
      obtain ⟨made, _, division, _⟩ := actual_being_by_origin L actual
      exact division.elim (fun can => Or.inr (Or.inl (made.mp can))) Or.inl
    | inr potential => exact Or.inr (Or.inr potential)
  · intro division
    rcases division with eq | ⟨a,made⟩ | potential
    · cases eq
      exact L.actual_real W.god L.source_actual
    · exact L.actual_real x (L.production a x made).1
    · exact potential.1

theorem sample_being_laws : BeingLaws sample where
  scope := {
    god_direct := by simp [World.subject, sample]
    god_substance := by simp [World.subject, sample]
    god_outside_categories := by simp [World.subject, sample]
    real_accident := ⟨.quantity, by simp [World.subject, sample], by simp [World.subject, sample]⟩
    mere_aggregate := ⟨.heap, rfl, by simp [World.subject, sample]⟩
  }
  catalogue := ⟨.realBeing, fun _ => Iff.rfl⟩
  actual_real x := by cases x <;> simp [sample]
  producible_real x := by cases x <;> simp [sample]
  intelligible_as_possible _ := id
  reason_only x := by cases x <;> simp [sample]
  source_actual := Or.inl rfl
  source_unproducible := by simp [sample]
  actual_creature_has_cause x actual other := by
    refine ⟨.god, ?_⟩
    cases x <;> simp_all [sample]
  production a x := by cases a <;> cases x <;> simp [sample]

theorem possible_tree_before_production :
    sample.inScope .possibleTree ∧ sample.merelyPossible .possibleTree ∧
    sample.conceivedAsPossible .possibleTree ∧ ¬ sample.isThoughtConstruct .possibleTree ∧
    Topic.possibleTree ≠ sample.god ∧ ¬ Adequate sample.inScope sample.existsHere := by
  apply unproduced_producible_in_world sample_being_laws
  · simp [sample]
  · rintro ⟨producer, made⟩
    simp [sample] at made

end Suarez.Integrated
