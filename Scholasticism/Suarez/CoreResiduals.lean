import Scholasticism.Suarez.Metaphysics

namespace Suarez.Integrated

variable {α : Type u} {w : World α}

theorem actual_and_unproducible_source (h : WorldBasis w) :
    w.existsHere w.god ∧ ¬ w.producible w.god := ⟨h.sourceActual, h.sourceUnproducible⟩

/-- Both witnesses for the independence argument about fixed attributes exist in every core world. -/
theorem actual_and_absent_of_basis (h : WorldBasis w) :
    ∃ a b, w.existsHere a ∧ ¬ w.existsHere b := by
  obtain ⟨b, _, outside⟩ := h.aggregate
  exact ⟨w.god, b, h.sourceActual, fun hb => outside ((h.scope b).mp (h.actualReal b hb))⟩

theorem producible_actual_has_producer (h : WorldBasis w) {x : α}
    (can : w.producible x) (here : w.existsHere x) : ∃ c, w.produces c x :=
  h.expansion.being.actual_creature_has_cause x here
    (fun eq => h.sourceUnproducible (eq ▸ can))

/-- The exact additional edge principle needed to replace ancestry by immediate production.
    The quantified source need not initially be assumed actual. An outgoing edge entails this. -/
theorem direct_source_iff_root_step (h : WorldBasis w) :
    (∀ x, w.existsHere x → x ≠ w.god → w.produces w.god x) ↔
    ∀ r x y, Unproduced w r → w.produces r x → w.produces x y → w.produces r y := by
  have roots := source_identification h.expansion
  have root : Unproduced w w.god := fun ⟨a, ha⟩ => h.sourceUnproducible (h.endpoints a _ ha).2.2
  constructor
  · intro supply r x y hr rx xy
    have eq := (roots.2 r (h.endpoints r x rx).1).mp hr
    subst r
    exact supply y (h.endpoints x y xy).2.1 (fun eq => root ⟨x, eq ▸ xy⟩)
  · intro step x hx other
    have path := roots.1 x hx
    exact ((path_iff_direct_from (fun a b => step w.god a b root) x).mp path).resolve_left
      (fun eq => other eq.symm)

/-- Four topics in different roles. Middle and term are actual products; the aggregate is absent. -/
inductive ResidualTopic where | source | middle | term | heap
  deriving DecidableEq

namespace ResidualTopic

private def edge (direct : Prop) (a x : ResidualTopic) : Prop :=
  (a = source ∧ x = middle) ∨ (a = middle ∧ x = term) ∨ (direct ∧ a = source ∧ x = term)

private def support (independent borne : Prop) (a x : ResidualTopic) : Prop :=
  (¬ independent ∧ a = middle ∧ x = source) ∨ (borne ∧ a = middle ∧ x = term)

private def endFor (finality : Prop) (a x : ResidualTopic) : Prop :=
  finality ∧ a = source ∧ (x = middle ∨ x = term)

private def view (d f i m b : Prop) : World ResidualTopic where
  actual x := x ≠ heap
  real x := x ≠ heap
  direct x := x ≠ heap
  god := source
  substance x := x = source ∨ x = middle
  immaterial x := m ∧ x = source
  categorized _ := False
  ofReason _ := False
  aggregate x := x = heap
  producible x := x = middle ∨ x = term
  intelligible x := x = middle ∨ x = term
  material := support i b
  formal _ _ := False
  efficient := edge d
  finalCause := endFor f
  inheres x a := b ∧ x = term ∧ a = middle
  dependsOn x a := (support i b a x ∨ False) ∨ edge d a x ∨ endFor f a x

private theorem basis (d f i m b : Prop) : WorldBasis (view d f i m b) := by
  let w := view d f i m b
  have fromSource (x) (hx : w.existsHere x) : ProductionPath w source x := by
    cases x with
    | source => exact .same _
    | middle => exact .step (Or.inl ⟨rfl,rfl⟩) (.same _)
    | term => exact .step (Or.inl ⟨rfl,rfl⟩) (.step (Or.inr (Or.inl ⟨rfl,rfl⟩)) (.same _))
    | heap => exact (hx rfl).elim
  exact {
    scope := fun _ => Iff.rfl
    sourceSubstance := Or.inl rfl
    sourceOutsideCategories := id
    feature := ⟨term, by simp [ResidualTopic.view], by simp [ResidualTopic.view]⟩
    aggregate := ⟨heap, rfl, fun h => h rfl⟩
    actualReal := fun _ => id
    producibleReal := by rintro x (rfl|rfl) <;> simp [ResidualTopic.view]
    intelligibility := fun _ => id
    intentional := fun _ h => h.elim
    sourceActual := by simp [ResidualTopic.view]
    sourceUnproducible := by simp [ResidualTopic.view]
    ancestry := fun x y hx hy => ⟨source, fromSource x hx, fromSource y hy⟩
    endpoints := by
      rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩) <;> simp [ResidualTopic.view]
    contribution := fun _ _ => Iff.rfl
    inherence := by rintro _ _ ⟨hb, rfl, rfl⟩; exact ⟨by simp [ResidualTopic.view], by simp [ResidualTopic.view], by simp [ResidualTopic.view], Or.inr ⟨hb,rfl,rfl⟩⟩ }

end ResidualTopic

/-- Nine independently variable claims over one domain, with the source, two actual products and
    the excluded aggregate fixed. The last four claims concern the prescribed attribute relations. -/
theorem joint_extension_choices (direct finality independent immaterial borne
    undivided knowable fitting bearer : Prop) :
    ∃ (w : World ResidualTopic) (a : Attributes ResidualTopic), WorldBasis w ∧
      ((∀ x, w.existsHere x → x ≠ w.god → w.produces w.god x) ↔ direct) ∧
      ((∀ c x, w.produces c x → ∃ e, w.isEndFor e x) ↔ finality) ∧
      ((¬ ∃ c, w.materiallySupports c w.god ∨ w.givesFormTo c w.god) ↔ independent) ∧
      (w.immaterial w.god ↔ immaterial) ∧ ((∃ x s, w.isBorneBy x s) ↔ borne) ∧
      ((∀ x, w.existsHere x → ¬ a.divided x) ↔ undivided) ∧
      ((∀ x, w.existsHere x → ∃ k, a.representableTo x k) ↔ knowable) ∧
      ((∀ x, w.existsHere x → ∃ p, a.fittingPerfection x p) ↔ fitting) ∧
      ((∀ x p, a.fittingPerfection x p → w.existsHere x) ↔ bearer) := by
  classical
  let w := ResidualTopic.view direct finality independent immaterial borne
  have h := ResidualTopic.basis direct finality independent immaterial borne
  obtain ⟨present, absent, hp, ha⟩ := actual_and_absent_of_basis h
  let base : Attributes ResidualTopic := ⟨fun _ => False, fun _ => False,
    fun _ _ => False, fun _ _ => False, fun _ _ => False⟩
  obtain ⟨a, _, _, rest⟩ :=
    attribute_clauses_independent w base hp ha undivided knowable fitting bearer
  refine ⟨w, a, h, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, rest⟩
  · intro all
    simpa [w, ResidualTopic.view, ResidualTopic.edge] using all .term (by simp [w, ResidualTopic.view]) (by simp [w, ResidualTopic.view])
  · intro hd x hx hg
    cases x <;> simp_all [w, ResidualTopic.view, ResidualTopic.edge]
  · intro all
    obtain ⟨e, he, _⟩ := all .source .middle (Or.inl ⟨rfl,rfl⟩)
    exact he
  · intro hf c x edge
    exact ⟨.source, hf, rfl, (h.endpoints c x edge).2.2⟩
  · intro no
    by_contra hi
    exact no ⟨.middle, Or.inl (Or.inl ⟨hi,rfl,rfl⟩)⟩
  · rintro hi ⟨c, mat | form⟩
    · simp [w, ResidualTopic.view, ResidualTopic.support, hi] at mat
    · exact form
  · exact ⟨And.left, fun hi => ⟨hi,rfl⟩⟩
  · rintro ⟨_, _, hb, _⟩
    exact hb
  · intro hb
    exact ⟨.term, .middle, hb, rfl, rfl⟩

end Suarez.Integrated
