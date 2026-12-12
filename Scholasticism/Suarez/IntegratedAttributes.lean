import Scholasticism.Suarez.IntegratedWorld
import Scholasticism.Suarez.Foundations04
import Scholasticism.Suarez.Foundations08
import Scholasticism.Suarez.Foundations10

namespace Suarez.Integrated

/-- IV.4, VIII.7 and X.3. An object can be undivided, available for accurate representation, and good
    in some respect appropriate to its kind. Accurate representability requires no actual human
    judgment. -/
structure Attributes (α : Type u) where
  divided : α → Prop
  divisible : α → Prop
  representableTo : α → α → Prop
  fittingPerfection : α → α → Prop
  suitedTo : α → α → Prop

variable {α : Type u} {σ : Type v}

def oneInAct (w : World α) (a : Attributes α) (x : α) :=
  w.existsHere x ∧ ¬ a.divided x

def trueInAct (w : World α) (a : Attributes α) (x : α) :=
  w.existsHere x ∧ ∃ i, a.representableTo x i

def goodInAct (a : Attributes α) (x : α) := ∃ p, a.fittingPerfection x p

/-- These three predicates interpret unity, truth and goodness of an actual thing.
    What fits an object may be its own nature or a feature that it bears. -/
@[simp] abbrev actuallyUndivided (w : World α) (a : Attributes α) := oneInAct w a
@[simp] abbrev actuallyExistsAndIsRepresentable (w : World α) (a : Attributes α) := trueInAct w a
@[simp] abbrev hasFittingFeature (a : Attributes α) := goodInAct a

structure AttributeLaws (w : World α) (a : Attributes α) : Prop where
  undivided : ∀ x, w.existsHere x → ¬ a.divided x
  continuum : ∃ x, w.existsHere x ∧ a.divisible x
  knowable : ∀ x, w.existsHere x → ∃ i, a.representableTo x i
  perfection : ∀ x, w.existsHere x → ∃ p, a.fittingPerfection x p
  bearer : ∀ x p, a.fittingPerfection x p → w.existsHere x
  suitability : ∀ x, w.existsHere x → ∃ y, a.suitedTo x y

/-- IV.4, VIII.7 and X.3. Each of the three predicates applies to exactly the actual things. They
    express different conditions, and each equivalence has its own proof. -/
theorem actual_attributes {w : World α} {a : Attributes α} (h : AttributeLaws w a) (x : α) :
    (actuallyUndivided w a x ↔ w.existsHere x) ∧ (actuallyExistsAndIsRepresentable w a x ↔ w.existsHere x) ∧
    (hasFittingFeature a x ↔ w.existsHere x) := by
  obtain ⟨c, hc⟩ := h.continuum
  have unity := convertibility_of_unity w.existsHere a.divided (actuallyUndivided w a)
    a.divisible c h.undivided (fun _ => Iff.rfl) hc
  have truth := transcendental_truth_of_things w.existsHere (actuallyExistsAndIsRepresentable w a)
    a.representableTo h.knowable (fun _ => Iff.rfl)
  have goodness := convertible_goodness w.existsHere (hasFittingFeature a) a.fittingPerfection a.suitedTo
    h.perfection (fun _ p hp => ⟨p, hp⟩) (fun x ⟨p, hp⟩ => h.bearer x p hp) h.suitability
  exact ⟨(unity.1 x).symm, truth x, goodness.1 x⟩

/-- Exact assumptions for coextension under the shared definitions. The section proofs also
    discuss a divisible continuum and what an object suits. Neither enters these equivalences. -/
theorem actual_attributes_iff (w : World α) (a : Attributes α) :
    (∀ x, (oneInAct w a x ↔ w.existsHere x) ∧ (trueInAct w a x ↔ w.existsHere x) ∧
      (goodInAct a x ↔ w.existsHere x)) ↔
    (∀ x, w.existsHere x → ¬ a.divided x) ∧
    (∀ x, w.existsHere x → ∃ i, a.representableTo x i) ∧
    (∀ x, w.existsHere x → ∃ p, a.fittingPerfection x p) ∧
    (∀ x p, a.fittingPerfection x p → w.existsHere x) := by
  constructor
  · intro laws
    exact ⟨fun x hx => ((laws x).1.mpr hx).2,
      fun x hx => ((laws x).2.1.mpr hx).2,
      fun x hx => (laws x).2.2.mpr hx,
      fun x p hp => (laws x).2.2.mp ⟨p, hp⟩⟩
  · rintro ⟨undivided, knowable, fitting, bearer⟩ x
    exact ⟨⟨And.left, fun hx => ⟨hx, undivided x hx⟩⟩,
      ⟨And.left, fun hx => ⟨hx, knowable x hx⟩⟩,
      ⟨fun ⟨p, hp⟩ => bearer x p hp, fitting x⟩⟩

/-- On a fixed world with an actual and an absent topic, realize any truth assignment to
    the four clauses above. Divisibility and suitability keep their original interpretations. -/
theorem attribute_clauses_independent (w : World α) (base : Attributes α) {here absent : α}
    (actual : w.existsHere here) (missing : ¬ w.existsHere absent)
    (unity knowledge perfection bearers : Prop) :
    ∃ a : Attributes α, a.divisible = base.divisible ∧ a.suitedTo = base.suitedTo ∧
      ((∀ x, w.existsHere x → ¬ a.divided x) ↔ unity) ∧
      ((∀ x, w.existsHere x → ∃ i, a.representableTo x i) ↔ knowledge) ∧
      ((∀ x, w.existsHere x → ∃ p, a.fittingPerfection x p) ↔ perfection) ∧
      ((∀ x p, a.fittingPerfection x p → w.existsHere x) ↔ bearers) := by
  let a : Attributes α := { base with
    divided := fun _ => ¬ unity
    representableTo := fun _ _ => knowledge
    fittingPerfection := fun x _ =>
      (w.existsHere x ∧ perfection) ∨ (¬ w.existsHere x ∧ ¬ bearers) }
  refine ⟨a, rfl, rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    exact Classical.byContradiction (h here actual)
  · exact fun hu _ _ hnu => hnu hu
  · intro h
    obtain ⟨_, hk⟩ := h here actual
    exact hk
  · exact fun hk _ _ => ⟨here, hk⟩
  · intro h
    obtain ⟨_, hp | hp⟩ := h here actual
    · exact hp.2
    · exact (hp.1 actual).elim
  · exact fun hp _ hx => ⟨here, Or.inl ⟨hx, hp⟩⟩
  · intro h
    exact Classical.byContradiction (fun hn => missing (h absent here (Or.inr ⟨missing, hn⟩)))
  · intro hb _ _ hf
    exact hf.elim And.left (fun h => (h.2 hb).elim)

/-- X.3 §26. A merely possible thing can have a feature fitting for its kind if it is realized in an
    admitted circumstance. The realization premise is explicit. The circumstances can represent
    alternatives without any temporal ordering. -/
theorem possible_goodness (world : σ → World α) (attributes : σ → Attributes α)
    (laws : ∀ t, AttributeLaws (world t) (attributes t)) (here : σ) (x : α)
    (realizable : (world here).canExist x ↔ ∃ t, (world t).existsHere x) :
    (world here).merelyPossible x ↔
      (∃ t, hasFittingFeature (attributes t) x) ∧ ¬ hasFittingFeature (attributes here) x := by
  have convert := fun t => (actual_attributes (laws t) x).2.2
  constructor
  · rintro ⟨real, absent⟩
    obtain ⟨t, produced⟩ := realizable.mp real
    exact ⟨⟨t, (convert t).mpr produced⟩, fun h => absent ((convert here).mp h)⟩
  · rintro ⟨⟨t, good⟩, absent⟩
    exact ⟨realizable.mpr ⟨t, (convert t).mp good⟩, fun h => absent ((convert here).mpr h)⟩

/-- A second admissible circumstance in which the possible tree is produced.
    All previously represented individuals retain their actual status. -/
def withSecondTree : World Topic :=
  { sample with
    actual := fun x => sample.existsHere x ∨ x = .possibleTree
    efficient := fun x y => sample.produces x y ∨ (x = .god ∧ y = .possibleTree)
    dependsOn := fun y x => sample.dependsOn y x ∨ (x = .god ∧ y = .possibleTree) }

def circumstance : Bool → World Topic
  | false => sample
  | true => withSecondTree

def illustration (w : World Topic) : Attributes Topic where
  divided := w.aggregate
  divisible x := x = .quantity
  representableTo x i := w.canExist x ∧ i = .god
  fittingPerfection x p := w.existsHere x ∧ (p = x ∨ w.isBorneBy p x)
  suitedTo x y := w.existsHere x ∧ (x = y ∨ w.dependsOn y x ∨ w.isBorneBy x y)

theorem circumstance_attribute_laws (t : Bool) :
    AttributeLaws (circumstance t) (illustration (circumstance t)) where
  undivided x h := by
    cases t <;> cases x <;> simp_all [illustration, circumstance, withSecondTree, sample]
  continuum := ⟨.quantity, by cases t <;> simp [circumstance, withSecondTree, sample], rfl⟩
  knowable x h := ⟨.god, by cases t <;> cases x <;> simp_all [circumstance, withSecondTree, sample], rfl⟩
  perfection x h := ⟨x, h, Or.inl rfl⟩
  bearer _ _ h := h.1
  suitability x h := ⟨x, h, Or.inl rfl⟩

theorem sample_realizable (x : Topic) : sample.canExist x ↔ ∃ t, (circumstance t).existsHere x := by
  constructor
  · intro hx
    exact ⟨true, by cases x <;> simp_all [circumstance, withSecondTree, sample]⟩
  · rintro ⟨t, ht⟩
    cases t <;> cases x <;> simp_all [circumstance, withSecondTree, sample]

theorem sample_possible_goodness (x : Topic) :
    sample.merelyPossible x ↔ (∃ t, hasFittingFeature (illustration (circumstance t)) x) ∧
      ¬ hasFittingFeature (illustration sample) x :=
  possible_goodness circumstance (fun t => illustration (circumstance t))
    circumstance_attribute_laws false x (sample_realizable x)

end Suarez.Integrated
