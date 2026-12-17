import Scholasticism.Suarez.WorldExtension
import Mathlib.Data.Fintype.Basic

namespace Suarez.Integrated

/-- The elementary laws making up the fifteen conditions on the world reduct. -/
inductive WorldClause where
  | scopePossible | possibleScope | sourceSubstance | sourceOutsideCategories | feature | aggregate
  | actualReal | producibleReal | intelligibility | intentional | sourceActual | sourceUnproducible
  | ancestry | producerActual | productActual | productProducible | causeDependence | dependenceCause
  | featureActual | bearerActual | featureNonsubstance | materialSupport
  deriving DecidableEq

variable {α : Type u}

private abbrev elementaryFormula (w : World α) (common : Prop) : WorldClause → Prop
  | .scopePossible => ∀ x, w.inScope x → w.canExist x
  | .possibleScope => ∀ x, w.canExist x → w.inScope x
  | .sourceSubstance => w.substance w.god
  | .sourceOutsideCategories => ¬ w.categorized w.god
  | .feature => ∃ x, w.inScope x ∧ ¬ w.substance x
  | .aggregate => ∃ x, w.aggregate x ∧ ¬ w.inScope x
  | .actualReal => ∀ x, w.existsHere x → w.canExist x
  | .producibleReal => ∀ x, w.producible x → w.canExist x
  | .intelligibility => ∀ x, w.producible x → w.conceivedAsPossible x
  | .intentional => ∀ x, w.isThoughtConstruct x → ¬ w.canExist x
  | .sourceActual => w.existsHere w.god
  | .sourceUnproducible => ¬ w.producible w.god
  | .ancestry => common
  | .producerActual => ∀ c x, w.produces c x → w.existsHere c
  | .productActual => ∀ c x, w.produces c x → w.existsHere x
  | .productProducible => ∀ c x, w.produces c x → w.producible x
  | .causeDependence => ∀ c x, w.properCause c x → w.dependsOn x c
  | .dependenceCause => ∀ c x, w.dependsOn x c → w.properCause c x
  | .featureActual => ∀ f b, w.isBorneBy f b → w.existsHere f
  | .bearerActual => ∀ f b, w.isBorneBy f b → w.existsHere b
  | .featureNonsubstance => ∀ f b, w.isBorneBy f b → ¬ w.substance f
  | .materialSupport => ∀ f b, w.isBorneBy f b → w.materiallySupports b f

/-- Satisfaction uses reflexive transitive production paths for the ancestry clause. -/
def WorldClause.Holds (clause : WorldClause) (w : World α) : Prop :=
  elementaryFormula w (CommonAncestry w) clause

theorem world_basis_iff_all_clauses (w : World α) :
    WorldBasis w ↔ ∀ c : WorldClause, c.Holds w := by
  constructor
  · intro h c
    cases c
    exacts [fun x => (h.scope x).mpr, fun x => (h.scope x).mp, h.sourceSubstance,
      h.sourceOutsideCategories, h.feature, h.aggregate, h.actualReal, h.producibleReal,
      h.intelligibility, h.intentional, h.sourceActual, h.sourceUnproducible, h.ancestry,
      fun c x e => (h.endpoints c x e).1, fun c x e => (h.endpoints c x e).2.1,
      fun c x e => (h.endpoints c x e).2.2, fun c x => (h.contribution c x).mp,
      fun c x => (h.contribution c x).mpr, fun f b e => (h.inherence f b e).1,
      fun f b e => (h.inherence f b e).2.1, fun f b e => (h.inherence f b e).2.2.1,
      fun f b e => (h.inherence f b e).2.2.2]
  · intro h
    exact {
      scope := fun x => ⟨h .possibleScope x, h .scopePossible x⟩
      sourceSubstance := h .sourceSubstance
      sourceOutsideCategories := h .sourceOutsideCategories
      feature := h .feature
      aggregate := h .aggregate
      actualReal := h .actualReal
      producibleReal := h .producibleReal
      intelligibility := h .intelligibility
      intentional := h .intentional
      sourceActual := h .sourceActual
      sourceUnproducible := h .sourceUnproducible
      ancestry := h .ancestry
      endpoints := fun c x e => ⟨h .producerActual c x e, h .productActual c x e, h .productProducible c x e⟩
      contribution := fun c x => ⟨h .causeDependence c x, h .dependenceCause c x⟩
      inherence := fun f b e => ⟨h .featureActual f b e, h .bearerActual f b e,
        h .featureNonsubstance f b e, h .materialSupport f b e⟩ }

/-- Three topics suffice. Each row below changes the displayed defaults, using
    ordered pairs in the same order as the corresponding relation on a world. -/
private structure Tables where
  actual : List (Fin 3) := [0]
  real : List (Fin 3) := [0,1]
  direct : List (Fin 3) := [0,1]
  substance : List (Fin 3) := [0]
  categorized : List (Fin 3) := []
  aggregate : List (Fin 3) := [2]
  producible : List (Fin 3) := []
  intelligible : List (Fin 3) := []
  ofReason : List (Fin 3) := []
  formal : List (Fin 3 × Fin 3) := []
  material : List (Fin 3 × Fin 3) := []
  efficient : List (Fin 3 × Fin 3) := []
  inheres : List (Fin 3 × Fin 3) := []
  dependsOn : List (Fin 3 × Fin 3) := []

private abbrev tables : WorldClause → Tables
  | .scopePossible => { real := [0] }
  | .possibleScope => { real := [0, 1, 2] }
  | .sourceSubstance => { substance := [] }
  | .sourceOutsideCategories => { categorized := [0] }
  | .feature => { substance := [0, 1] }
  | .aggregate => { aggregate := [] }
  | .actualReal => { real := [1], direct := [1] }
  | .producibleReal => { producible := [2], intelligible := [2] }
  | .intelligibility => { producible := [1] }
  | .intentional => { ofReason := [1] }
  | .sourceActual => { actual := [] }
  | .sourceUnproducible => { producible := [0], intelligible := [0] }
  | .ancestry => { actual := [0, 1] }
  | .producerActual =>
    { actual := [0, 1], producible := [1], intelligible := [1],
      efficient := [(0,1), (2,1)],
      dependsOn := [(1,0), (1,2)] }
  | .productActual =>
    { producible := [1], intelligible := [1],
      efficient := [(0,1)],
      dependsOn := [(1,0)] }
  | .productProducible => { actual := [0, 1], efficient := [(0,1)], dependsOn := [(1,0)] }
  | .causeDependence => { formal := [(0,0)] }
  | .dependenceCause => { dependsOn := [(0,0)] }
  | .featureActual => { material := [(0,1)], inheres := [(1,0)], dependsOn := [(1,0)] }
  | .bearerActual =>
    { actual := [0, 1], producible := [1], intelligible := [1],
      material := [(2,1)],
      efficient := [(0,1)],
      inheres := [(1,2)],
      dependsOn := [(1,0), (1,2)] }
  | .featureNonsubstance => { material := [(0,0)], inheres := [(0,0)], dependsOn := [(0,0)] }
  | .materialSupport =>
    { actual := [0, 1], producible := [1], intelligible := [1],
      efficient := [(0,1)],
      inheres := [(1,0)],
      dependsOn := [(1,0)] }

private abbrev separationWorld (omitted : WorldClause) : World (Fin 3) where
  actual x := x ∈ (tables omitted).actual
  real x := x ∈ (tables omitted).real
  direct x := x ∈ (tables omitted).direct
  substance x := x ∈ (tables omitted).substance
  immaterial _ := False
  categorized x := x ∈ (tables omitted).categorized
  ofReason x := x ∈ (tables omitted).ofReason
  aggregate x := x ∈ (tables omitted).aggregate
  producible x := x ∈ (tables omitted).producible
  intelligible x := x ∈ (tables omitted).intelligible
  god := 0
  formal x y := (x,y) ∈ (tables omitted).formal
  material x y := (x,y) ∈ (tables omitted).material
  efficient x y := (x,y) ∈ (tables omitted).efficient
  finalCause _ _ := False
  inheres x y := (x,y) ∈ (tables omitted).inheres
  dependsOn x y := (x,y) ∈ (tables omitted).dependsOn

private abbrev immediateCommon (w : World α) : Prop :=
  ∀ x y, w.existsHere x → w.existsHere y →
    ∃ a, (a = x ∨ w.produces a x) ∧ (a = y ∨ w.produces a y)

private theorem ancestry_on_separation_world (omitted : WorldClause) :
    CommonAncestry (separationWorld omitted) ↔ immediateCommon (separationWorld omitted) := by
  let w := separationWorld omitted
  have noPair : ∀ a b c, ¬ (w.produces a b ∧ w.produces b c) := by
    dsimp only [w]
    cases omitted <;> decide
  have transitive : ∀ a b c, w.produces a b → w.produces b c → w.produces a c :=
    fun a b c ab bc => (noPair a b c ⟨ab,bc⟩).elim
  change (∀ x y, w.existsHere x → w.existsHere y → ∃ a, ProductionPath w a x ∧ ProductionPath w a y) ↔ _
  simp only [production_path_in_transitive_order transitive]

/-- Independence in the fixed world vocabulary. For each clause the witness has
    three topics and satisfies precisely the other twenty-one clauses. -/
theorem elementary_world_basis_independent (omitted : WorldClause) :
    ∃ w : World (Fin 3), ∀ c : WorldClause, c.Holds w ↔ c ≠ omitted := by
  refine ⟨separationWorld omitted, ?_⟩
  intro c
  unfold WorldClause.Holds
  rw [propext (ancestry_on_separation_world omitted)]
  cases omitted <;> cases c <;> unfold elementaryFormula <;>
    (try unfold World.properCause) <;> decide

/-- The exact range of sizes. The source and its nonsubstantial counterpart are in
    scope. An excluded aggregate supplies a third, distinct topic. Conversely any
    three distinct topics suffice, even in a domain containing further topics. -/
theorem world_basis_domain_iff (α : Type u) :
    (∃ w : World α, WorldBasis w) ↔ ∃ g f a : α, g ≠ f ∧ g ≠ a ∧ f ≠ a := by
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨f, feature, nonsubstance⟩ := h.feature
    obtain ⟨a, _, excluded⟩ := h.aggregate
    have source := (h.scope _).mp (h.actualReal _ h.sourceActual)
    refine ⟨w.god, f, a, ?_, ?_, ?_⟩
    · rintro rfl
      exact nonsubstance h.sourceSubstance
    · rintro rfl
      exact excluded source
    · rintro rfl
      exact excluded feature
  · rintro ⟨g, f, a, gf, ga, fa⟩
    let w : World α := {
      actual := fun x => x = g, real := fun x => x = g ∨ x = f, substance := fun x => x = g
      immaterial := fun _ => False, categorized := fun _ => False, ofReason := fun _ => False
      aggregate := fun x => x = a, direct := fun x => x = g ∨ x = f
      producible := fun _ => False, intelligible := fun _ => False, god := g
      material := fun _ _ => False, formal := fun _ _ => False, efficient := fun _ _ => False
      finalCause := fun _ _ => False, inheres := fun _ _ => False, dependsOn := fun _ _ => False }
    refine ⟨w, {
      scope := fun _ => Iff.rfl
      sourceSubstance := rfl
      sourceOutsideCategories := id
      feature := ⟨f, Or.inr rfl, gf.symm⟩
      aggregate := ⟨a, rfl, fun p => p.elim ga.symm fa.symm⟩
      actualReal := fun _ h => Or.inl h
      producibleReal := fun _ h => h.elim
      intelligibility := fun _ => id
      intentional := fun _ h => h.elim
      sourceActual := rfl
      sourceUnproducible := id
      ancestry := ?_
      endpoints := fun _ _ h => h.elim
      contribution := ?_
      inherence := fun _ _ h => h.elim }⟩
    · intro x y hx hy
      change x = g at hx
      change y = g at hy
      subst x
      subst y
      exact ⟨g, .same _, .same _⟩
    · intro _ _
      change ((False ∨ False) ∨ False ∨ False) ↔ False
      simp

theorem system_domain_iff (α : Type u) :
    (∃ w : World α, ∃ a : Attributes α, Nonempty (System w a α)) ↔
      ∃ g f a : α, g ≠ f ∧ g ≠ a ∧ f ≠ a := by
  simpa only [world_admits_system_iff] using world_basis_domain_iff α

theorem three_topic_world_basis : ∃ w : World (Fin 3), WorldBasis w :=
  (world_basis_domain_iff _).mpr ⟨0, 1, 2, by decide⟩

end Suarez.Integrated
