import Scholasticism.Suarez.Metaphysics

namespace Suarez.Integrated.LateCore

/-- For an actual incidence the core supplies a real dependent feature and an actual
    material bearer. It does not introduce an incidence for every possible feature. -/
theorem actual_incidence {w : World α} (h : WorldBasis w) {f b : α}
    (incidence : w.isBorneBy f b) :
    w.inScope f ∧ ¬w.substance f ∧ w.existsHere b ∧ w.materiallySupports b f ∧ w.dependsOn f b := by
  obtain ⟨actual, bearer, feature, support⟩ := h.inherence f b incidence
  exact ⟨(h.scope f).mp (h.actualReal f actual), feature, bearer, support,
    (h.contribution b f).mp (Or.inl (Or.inl support))⟩

/-- The positive alterable part of the five-point model is the incidence table:
    topics 1 and 2 may be borne features, 0 and 3 are substances, and 4 is an
    excluded aggregate. Every actual topic is the source or its direct product. -/
private def admissible (r : Fin 5 → Fin 5 → Prop) (f b : Fin 5) : Prop :=
  (f = 1 ∨ f = 2) ∧ b ≠ 4 ∧ r f b

private def edge (c x : Fin 5) : Prop := c = 0 ∧ x ≠ 0 ∧ x ≠ 4

def incidenceWorld (r : Fin 5 → Fin 5 → Prop) : World (Fin 5) where
  god := 0
  actual x := x ≠ 4
  real x := x ≠ 4
  direct x := x ≠ 4
  substance x := x = 0 ∨ x = 3
  immaterial _ := False
  categorized _ := False
  aggregate x := x = 4
  ofReason _ := False
  producible x := x ≠ 0 ∧ x ≠ 4
  intelligible x := x ≠ 0 ∧ x ≠ 4
  material b f := admissible r f b
  formal _ _ := False
  efficient := edge
  finalCause _ _ := False
  inheres := admissible r
  dependsOn f b := admissible r f b ∨ edge b f

theorem incidence_world_basis (r : Fin 5 → Fin 5 → Prop) : WorldBasis (incidenceWorld r) := by
  have path (x : Fin 5) (hx : x ≠ 4) : ProductionPath (incidenceWorld r) 0 x := by
    by_cases h : x = 0
    · subst x; exact .same _
    · exact .step ⟨rfl,h,hx⟩ (.same _)
  refine {
    scope := fun _ => Iff.rfl
    sourceSubstance := Or.inl rfl
    sourceOutsideCategories := id
    feature := ⟨1, by dsimp [World.inScope, World.existsHere, incidenceWorld]; decide, by dsimp [World.inScope, World.existsHere, incidenceWorld]; decide⟩
    aggregate := ⟨4,rfl,fun h => h rfl⟩
    actualReal := fun _ => id
    producibleReal := fun _ => And.right
    intelligibility := fun _ => id
    intentional := fun _ h => h.elim
    sourceActual := by dsimp [World.inScope, World.existsHere, incidenceWorld]; decide
    sourceUnproducible := fun h => h.1 rfl
    ancestry := fun x y hx hy => ⟨0,path x hx,path y hy⟩
    endpoints := ?_
    contribution := ?_
    inherence := ?_ }
  · rintro c x ⟨rfl,nz,actual⟩
    exact ⟨by dsimp [World.inScope, World.existsHere, incidenceWorld]; decide,actual,nz,actual⟩
  · intro b f
    change ((admissible r f b ∨ False) ∨ edge b f ∨ False) ↔ _
    simp [incidenceWorld]
  · intro f b i
    change admissible r f b at i
    refine ⟨?_,i.2.1,?_,i⟩ <;> rcases i.1 with e|e <;> subst f <;> dsimp [World.existsHere, incidenceWorld] <;> decide

/-- The requirement of one bearer in XLVII.6 is independent even if both
    candidates are distinct actual substances. Here the very same feature is
    borne by each. Which features represent simple relations is additional data. -/
theorem two_substantial_bearers :
    ∃ w : World (Fin 5), WorldBasis w ∧ ∃ f b c, b ≠ c ∧
      w.substance b ∧ w.substance c ∧ w.isBorneBy f b ∧ w.isBorneBy f c := by
  refine ⟨incidenceWorld (fun f b => f = 1 ∧ (b = 0 ∨ b = 3)), incidence_world_basis _, 1,0,3,?_⟩
  dsimp [World.isBorneBy, World.materiallySupports, incidenceWorld, admissible]; decide

/-- Two successive incidences need not give material support through the
    intermediary (XIV.4 and XXXVII.2). -/
theorem support_need_not_compose :
    ∃ w : World (Fin 5), WorldBasis w ∧ ∃ a f b,
      w.isBorneBy a f ∧ w.isBorneBy f b ∧ ¬ w.materiallySupports b a := by
  refine ⟨incidenceWorld (fun f b => (f = 1 ∧ b = 2) ∨ (f = 2 ∧ b = 3)),
    incidence_world_basis _,1,2,3,?_⟩
  dsimp [World.isBorneBy, World.materiallySupports, incidenceWorld, admissible]; decide

/-- Despite its mandatory in-scope non-substance, sorts, dates, spatial
    locations, actual incidences, and intentional objects are not supplied by
    the world-existence theorem. This example has empty incidence, category,
    immateriality and thought-construct extensions simultaneously. -/
theorem unoccupied_late_predicates :
    ∃ w : World (Fin 5), WorldBasis w ∧
      (∀ f b, ¬ w.isBorneBy f b) ∧ (∀ x, ¬ w.categorized x) ∧
      (∀ x, ¬ w.immaterial x) ∧ (∀ x, ¬ w.isThoughtConstruct x) := by
  refine ⟨incidenceWorld (fun _ _ => False), incidence_world_basis _, ?_, ?_, ?_, ?_⟩
  · intro f b h; exact h.2.2
  all_goals intro x; exact id

/-- In the positive and negative cases of XLV.1–2, missingness follows by
    projection. Bare denial has no natural-aptitude conjunct. -/
theorem privation_implies_lack {subject feature : Type*}
    (privation lack apt : subject → feature → Prop)
    (criterion : ∀ s q, privation s q → lack s q ∧ apt s q) :
    ∀ s q, privation s q → lack s q := fun s q h => (criterion s q h).1

/-- XLVI.2 and XLVII.18. If degree of likeness is determined by a ground
    comparison, change of degree entails change in the ground comparison. -/
theorem degree_change_requires_ground_change {u d : Type*} (degree : u → d)
    {a b : u} (change : degree a ≠ degree b) : a ≠ b :=
  fun same => change (congrArg degree same)

/-- XL.8, L.8, LI.3: a witness of successive relocation of one spirit yields
    the existential two-place example. Continuity is unnecessary for this projection. -/
theorem successive_spatial_witness {spirit stage place : Type*}
    (present : spirit → stage → place → Prop) (before : stage → stage → Prop)
    {s : spirit} {i j : stage} {a b : place}
    (ordered : before i j) (distinct : a ≠ b) (first : present s i a) (second : present s j b) :
    ∃ t u p q, before t u ∧ p ≠ q ∧ present s t p ∧ present s u q :=
  ⟨i,j,a,b,ordered,distinct,first,second⟩

/-- A difference in the set of sources excludes identity of the actions even
    when an action has several cooperating sources (XXII.3 and XLVIII.3). -/
theorem unequal_source_profiles {act source : Type*} (fromSource : act → source → Prop)
    {a b : act} {s : source} (first : fromSource a s) (other : ¬ fromSource b s) : a ≠ b :=
  fun e => other (e ▸ first)

/-- Fix any world satisfying all 22 elementary laws, one bearer and an always
    suitable ground. The world supplies an actual counterpart (the source) and
    an absent candidate (the excluded aggregate). Vary only the relation to
    these candidates. Sufficiency of the ground with an existing counterpart
    and necessity of an existing counterpart realize all four truth assignments. -/
theorem relation_tests_over_full_basis {w : World α} (h : WorldBasis w) (s n : Prop) :
    ∃ R : α → Prop, ((∀ t, w.existsHere t → R t) ↔ s) ∧
      ((∀ t, R t → w.existsHere t) ↔ n) := by
  classical
  obtain ⟨a, _, outside⟩ := h.aggregate
  have absent : ¬ w.existsHere a := fun ha => outside ((h.scope a).mp (h.actualReal a ha))
  let R := fun x => if w.existsHere x then s else ¬n
  refine ⟨R, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · intro all
    simpa [R,h.sourceActual] using all w.god h.sourceActual
  · intro hs t ht
    simpa [R,ht] using hs
  · intro all
    by_contra hn
    exact absent (all a (by simpa [R,absent] using hn))
  · intro hn t ht
    by_contra ha
    exact (by simpa [R,ha] using ht : ¬n) hn

/-- The XIV.4 witness supplies two immediate incidences, with different bearers.
    The physical-accident reading of XXXVII.1 supplies intrinsic determination. -/
theorem color_and_quantity_comparison {w : World α} (h : WorldBasis w)
    (intrinsic : α → α → Prop) (physical : ∀ f b, w.isBorneBy f b → intrinsic f b)
    {color quantity body : α} (c : w.isBorneBy color quantity) (q : w.isBorneBy quantity body) :
    intrinsic color quantity ∧ intrinsic quantity body ∧ w.inScope color ∧ w.inScope quantity :=
  ⟨physical _ _ c, physical _ _ q, (actual_incidence h c).1, (actual_incidence h q).1⟩

/-- Every positive line length in the integrated geometric interpretation has
    one direction and the same dimensional kind, also after a change of size. -/
theorem pure_length_change (old new : Nat) :
    Categories.dimension (.line old) = 1 ∧ Categories.dimension (.line new) = 1 ∧
    Categories.measureSpecies (.line old) = Categories.measureSpecies (.line new) := ⟨rfl,rfl,rfl⟩

/-- XVI.1, applied to the external member of XLII.1. -/
theorem external_description_no_intrinsic_change
    (union mode difference : α → α → Prop) {x b : α}
    (internal : difference x b → union x b ∨ mode x b)
    (external : ¬union x b ∧ ¬mode x b) : ¬difference x b :=
  fun d => (internal d).elim external.1 external.2

/-- The converse half of the fourfold division in XLII.2 applies to an
    arbitrary outline as a member of its shape branch. -/
theorem outline_meets_quality_test (disposition power sensible shape : α → Prop)
    (positive settled absolute nonquantitative : α → Prop)
    (classes : ∀ q, disposition q ∨ power q ∨ sensible q ∨ shape q →
      positive q ∧ settled q ∧ absolute q ∧ nonquantitative q)
    {q : α} (outline : shape q) : positive q ∧ settled q ∧ absolute q ∧ nonquantitative q :=
  classes q (Or.inr (Or.inr (Or.inr outline)))

/-- The therapeutic choice in XI.3 takes the treatment as a means to recovery.
    The further end is an existential comparison, not a law about all acts. -/
theorem therapeutic_further_end (asMeans : act → goal → Prop) {therapy : act} {recovery : goal}
    (purpose : asMeans therapy recovery) : ∃ a e, asMeans a e := ⟨therapy,recovery,purpose⟩

/-- XLV.1 supplies classification by extremes of one kind; XLI.5 supplies exclusion. -/
theorem requirements_of_strict_contraries {pair : Type*}
    (contrary positiveExtremes fullExclusion : pair → Prop)
    (classification : ∀ p, contrary p → positiveExtremes p)
    (incompatible : ∀ p, contrary p → fullExclusion p) :
    ∀ p, contrary p → positiveExtremes p ∧ fullExclusion p :=
  fun p h => ⟨classification p h,incompatible p h⟩

/-- The printed first-instant comparison in XV.3 yields an instance of the
    case in L.2 once a first instant is interpreted as an attained beginning. -/
theorem first_instant_case {time : Type*} (before : time → time → Prop)
    (present : α → time → Prop) {x : α} {t : time}
    (begins : present x t ∧ ∀ u, before u t → ¬present x u) :
    ∃ y t, present y t ∧ ¬∃ u, before u t ∧ present y u := by
  exact ⟨x,t,begins.1,fun ⟨u,prior,earlier⟩ => begins.2 u prior earlier⟩

/-- XXXV.3 supplies an incorruptible created witness for L.3 because natural
    destruction of the selected kind would require disintegration of bodily parts. -/
theorem incorruptible_creature_witness (created parts destroyed : α → Prop)
    {s : α} (creature : created s) (immaterial : ¬parts s)
    (dissolution : destroyed s → parts s) : ∃ x, created x ∧ ¬destroyed x :=
  ⟨s,creature,fun d => immaterial (dissolution d)⟩

/-- An actual increase in the chosen orchard interpretation. This witnesses
    consistency of the case; it is separate from the mere lower-degree premise XVIII.9. -/
theorem orchard_heat_increase :
    Categories.inheresAt .paired (.heat .fruit) .fruit ∧
    Categories.inheresAt .warmer (.heat .fruit) .fruit ∧
    Categories.intensity .paired .fruit < Categories.intensity .warmer .fruit := by
  norm_num [Categories.inheresAt, Categories.present, Categories.instant, Categories.owner,
    Categories.topic, Categories.intensity, Change.atTime, sample]

/-- A complete created whole witnesses creation of a subsisting thing once the
    whole's subsistence has been established. Without that bridge the two claims separate. -/
theorem whole_creation_and_subsistence (createdBy : act → α → Prop)
    (complete subsists : α → Prop) {actOfCreation : act} {sky : α}
    (creates : createdBy actOfCreation sky) (whole : complete sky) :
    (∃ a x, createdBy a x ∧ complete x) ∧
    ((complete sky → subsists sky) → ∃ a x, createdBy a x ∧ subsists x) :=
  ⟨⟨actOfCreation,sky,creates,whole⟩,fun bridge => ⟨actOfCreation,sky,creates,bridge whole⟩⟩

end Suarez.Integrated.LateCore
