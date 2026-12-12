import Scholasticism.Suarez.Metaphysics

namespace Suarez.Integrated

variable {α : Type u} {w : World α}

/-- The catalogue witness here uses the extensional area of inquiry already included
    in the basis. It therefore expresses a consequence of the reduct, not an independent
    derivation of the original I.1 premise ahead of the scope conclusion. -/
theorem early_scope_tests (h : WorldBasis w) :
    (∃ p, Adequate w.inScope (w.subject.covers p)) ∧
    (w.canExist w.god ∧ w.inScope w.god ∧ w.substance w.god ∧ ¬ w.categorized w.god) ∧
    (∃ x, w.inScope x ∧ ¬ w.substance x) ∧ (∃ x, w.aggregate x ∧ ¬ w.inScope x) := by
  have source := h.actualReal _ h.sourceActual
  exact ⟨⟨.realBeing, h.scope⟩,
    ⟨source, (h.scope _).mp source, h.sourceSubstance, h.sourceOutsideCategories⟩,
    h.feature, h.aggregate⟩

theorem early_excluded_aggregate (h : WorldBasis w) :
    ∃ x, w.aggregate x ∧ ¬ w.canExist x ∧ ¬ w.existsHere x := by
  obtain ⟨x, ha, outside⟩ := h.aggregate
  have impossible : ¬ w.canExist x := fun hx => outside ((h.scope x).mp hx)
  exact ⟨x, ha, impossible, fun hx => impossible (h.actualReal x hx)⟩

/-- II.5's retained modal bridge suffices for the nominal reading of the
    positive determinations considered in III.1, including absent candidates. -/
theorem early_positive_addition (h : WorldBasis w) (positive : α → Prop)
    (possibleWhenAbsent : ∀ x, positive x → ¬ w.existsHere x → w.canExist x)
    {x : α} (proposed : positive x) : w.inScope x := by
  apply (h.scope x).mp
  by_cases actual : w.existsHere x
  · exact h.actualReal x actual
  · exact possibleWhenAbsent x proposed actual

/-- V.2 supplies an example for VI.1 when the resemblance under discussion is
    agreement on precisely the species already used to identify the pair. -/
theorem early_kind_witness {κ : Type v} (species : α → κ) {p q : α}
    (distinct : p ≠ q) (common : species p = species q) :
    ∃ x y, x ≠ y ∧ ∃ k, species x = k ∧ species y = k :=
  ⟨p, q, distinct, species q, common, rfl⟩

/-- VI.2's ability to attend to a nature while leaving out the individual
    can be used in VI.4 for the very same kind as in VI.1. No ability to select
    arbitrary similarities or to compare the two individuals is assumed. -/
theorem early_shared_abstraction {κ : Type v} (species : α → κ)
    (canAttendWithoutToken : α → κ → Prop) {x y : α}
    (shared : species x = species y) (abstracts : canAttendWithoutToken x (species x)) :
    ∃ k, canAttendWithoutToken x k ∧ species x = k ∧ species y = k :=
  ⟨species x, abstracts, rfl, shared.symm⟩

/-- Apply the actual VIII.1 argument to the affirmative and negative commitments
    of a design. Its nonassertoric representations have no part in this test. -/
theorem early_design_assertion {β : Type v} (states : β → Prop) (correct : α → Prop)
    (affirmation denial : β → α)
    (affirm : ∀ p, correct (affirmation p) ↔ states p)
    (deny : ∀ p, correct (denial p) ↔ ¬ states p) (p : β) :
    (correct (affirmation p) ↔ states p) ∧ (correct (denial p) ↔ ¬ states p) ∧
    ((correct (affirmation p) ∨ correct (denial p)) ∧
      ¬ (correct (affirmation p) ∧ correct (denial p))) :=
  ⟨affirm p, deny p, truth_of_composition_and_division _ _ p states correct (affirm p) (deny p)⟩

/-- XIII.6 uses the accurate-representability premise of VIII.7 on an actual
    material subject. The epistemic premise is explicit. -/
theorem early_material_knowable {ι : Type v} (h : WorldBasis w)
    (accuratelyRepresents : α → ι → Prop)
    (intelligible : ∀ x, w.canExist x → ∃ i, accuratelyRepresents x i)
    {m : α} (actual : w.existsHere m) : ∃ i, accuratelyRepresents m i :=
  intelligible m (h.actualReal m actual)

/-- Once an attribute interpretation satisfying its own laws has been selected,
    the I.2 witness also meets the indivision requirement of IV.9. The same
    interpretation supplies the existential witnesses used in VIII.7 and X.3
    for actual topics. -/
theorem early_attribute_instances {a : Attributes α} (laws : AttributeLaws w a)
    (witness : ∃ x, w.existsHere x ∧ w.substance x ∧ w.immaterial x) :
    (∃ x, oneInAct w a x ∧ w.immaterial x) ∧
    (∀ x, w.existsHere x → (∃ i, a.representableTo x i) ∧ ∃ p, a.fittingPerfection x p) := by
  obtain ⟨x, actual, _, immaterial⟩ := witness
  exact ⟨⟨x, ⟨actual, laws.undivided x actual⟩, immaterial⟩,
    fun y hy => ⟨laws.knowable y hy, laws.perfection y hy⟩⟩

theorem early_role_division (h : WorldBasis w) (c x : α) :
    (w.properCause c x ↔ w.dependsOn x c) ∧
    (w.properCause c x ↔
      (w.materiallySupports c x ∨ w.givesFormTo c x) ∨ (w.produces c x ∨ w.isEndFor c x)) :=
  ⟨h.contribution c x, Iff.rfl⟩

theorem early_bearer_actual (h : WorldBasis w) {f b : α} (receives : w.isBorneBy f b) :
    w.existsHere f ∧ w.existsHere b ∧ ¬ w.substance f ∧ w.materiallySupports b f :=
  h.inherence _ _ receives

theorem early_mediated_support (h : WorldBasis w) {f q b : α}
    (feature : w.isBorneBy f q) (quantity : w.isBorneBy q b) :
    (∃ m, w.materiallySupports b m ∧ w.materiallySupports m f) ∧
      w.dependsOn q b ∧ w.dependsOn f q := by
  have bq := (h.inherence _ _ quantity).2.2.2
  have qf := (h.inherence _ _ feature).2.2.2
  exact ⟨⟨q, bq, qf⟩, (h.contribution _ _).mp (.inl (.inl bq)),
    (h.contribution _ _).mp (.inl (.inl qf))⟩

/-- The one material generation case of XIII.7 supplies the change-in-matter
    case required in XIII.9. The material contribution follows also if the
    earlier per-case support rule is retained. -/
theorem early_generation_reuse (liesIn arisesIn constituent supports : α → α → Prop)
    (exampleCase : ∃ m g f whole, liesIn g m ∧ arisesIn f m ∧ constituent m whole) :
    (∃ m g, liesIn g m) ∧ ((∀ m x, liesIn x m ∨ arisesIn x m ∨ constituent m x → supports m x) →
      ∃ m g, liesIn g m ∧ supports m g) := by
  obtain ⟨m, g, f, whole, change, form, part⟩ := exampleCase
  refine ⟨⟨m, g, change⟩, ?_⟩
  intro support
  have results := Causes.dm_13_07_effects_of_matter liesIn arisesIn constituent supports
    m g f whole change form part (support m)
  exact ⟨m, g, change, results.1⟩

private abbrev materialEdge (c x : Fin 4) := (c = 0 ∧ x = 1) ∨ (c = 1 ∧ x = 2)
private abbrev formalEdge (c x : Fin 4) := c = 0 ∧ x = 0
private abbrev efficientEdge (c x : Fin 4) := c = 0 ∧ x ≠ 0 ∧ x ≠ 3

/-- 0 bears 1 and 1 bears 2. The material relation contains exactly those two
    edges. Vertex 0 efficiently produces both other actual vertices. -/
private abbrev earlyWorld : World (Fin 4) where
  actual x := x ≠ 3
  real x := x ≠ 3
  direct x := x ≠ 3
  substance x := x = 0
  immaterial _ := False
  categorized _ := False
  ofReason _ := False
  aggregate x := x = 3
  producible x := x ≠ 0 ∧ x ≠ 3
  intelligible x := x ≠ 0 ∧ x ≠ 3
  god := 0
  material := materialEdge
  formal := formalEdge
  efficient := efficientEdge
  finalCause _ _ := False
  inheres f b := materialEdge b f
  dependsOn x c := (materialEdge c x ∨ formalEdge c x) ∨ efficientEdge c x ∨ False

private theorem earlyWorld_basis : WorldBasis earlyWorld where
  scope _ := Iff.rfl
  sourceSubstance := rfl
  sourceOutsideCategories := id
  feature := ⟨1, by decide, by decide⟩
  aggregate := ⟨3, rfl, by decide⟩
  actualReal _ := id
  producibleReal _ := And.right
  intelligibility _ := id
  intentional _ h := h.elim
  sourceActual := by decide
  sourceUnproducible := by decide
  ancestry := by
    have reach (x : Fin 4) (actual : earlyWorld.existsHere x) : ProductionPath earlyWorld 0 x := by
      by_cases eq : x = 0
      · subst x
        exact .same _
      · exact .step ⟨rfl, eq, actual⟩ (.same x)
    exact fun x y hx hy => ⟨0, reach x hx, reach y hy⟩
  endpoints := by decide
  contribution _ _ := Iff.rfl
  inherence := by decide

theorem early_immaterial_is_extra :
    ∃ w : World (Fin 4), WorldBasis w ∧ ¬ ∃ x, w.existsHere x ∧ w.immaterial x :=
  ⟨earlyWorld, earlyWorld_basis, fun ⟨_, _, h⟩ => h⟩

theorem early_quantity_is_extra :
    ∃ (w : World (Fin 4)) (quantity : Fin 4 → Prop), WorldBasis w ∧
      ¬ ∃ x, quantity x ∧ w.inScope x ∧ ¬ w.substance x :=
  ⟨earlyWorld, fun _ => False, earlyWorld_basis, fun ⟨_, h, _⟩ => h⟩

theorem early_causal_limits :
    ∃ w : World (Fin 4), WorldBasis w ∧ w.properCause 0 0 ∧ w.dependsOn 0 0 ∧
      w.isBorneBy 2 1 ∧ w.isBorneBy 1 0 ∧ ¬ w.substance 1 ∧ ¬ w.materiallySupports 0 2 :=
  ⟨earlyWorld, earlyWorld_basis, Or.inl (Or.inr ⟨rfl,rfl⟩), by decide⟩

end Suarez.Integrated
