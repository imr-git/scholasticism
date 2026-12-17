import Scholasticism.Suarez.IntegratedSystem

namespace Suarez.Integrated

/-- The history of the fruit, the realization of another possible tree, and
    extraordinary conservation of quantity use different circumstances. The
    same core premises can be interpreted at every one of them. -/
inductive Situation where
  | history (t : ℝ)
  | secondTree
  | separated

def Situation.world : Situation → World Topic
  | .history t => Change.atTime t
  | .secondTree => withSecondTree
  | .separated => separatedQuantity

/-- Sufficient model data for an order in which the first source supplies
    every other actual directly. The general first-source proof also allows
    longer derivations. -/
structure ImmediateSupply {α : Type u} (w : World α) : Prop where
  first : Unproduced w w.god
  actualProducer : ∀ c x, w.produces c x → w.existsHere c
  supplies : ∀ x, w.existsHere x → x ≠ w.god → w.produces w.god x

variable {α : Type u} {w : World α}

def ImmediateSupply.order (h : ImmediateSupply w) : TotalityLaws w where
  dependentCollection S := (∃ x, S x) ∧ (∀ x, S x → w.existsHere x) ∧ ¬ S w.god
  actualProducer := h.actualProducer
  fromMembers _ nonempty actual produced := ⟨nonempty, actual, fun hg => h.first (produced _ hg)⟩
  externalSource _ dep := by
    obtain ⟨⟨x, member⟩, actual, outside⟩ := dep
    exact ⟨w.god, x, outside, member, h.supplies _ (actual _ member) (fun eq => outside (eq ▸ member))⟩

theorem ImmediateSupply.common (h : ImmediateSupply w) : CommonAncestry w := by
  have path (x) (actual : w.existsHere x) : ProductionPath w w.god x := by
    by_cases eq : x = w.god
    · cases eq
      exact .same _
    · exact .step (h.supplies x actual eq) (.same x)
  exact fun x y hx hy => ⟨_, path _ hx, path _ hy⟩

namespace Situation

variable (v : Situation)

/-- Static predicates of essence and direct scope agree in every case. The
    changing indices concern actuality, support and exercise of causality. -/
private theorem static_subject : v.world.subject = sample.subject := by cases v <;> rfl
private theorem static_real : v.world.canExist = sample.canExist := by cases v <;> rfl
private theorem static_producible : v.world.producible = sample.producible := by cases v <;> rfl

private theorem actual_real (x : Topic) : v.world.existsHere x → v.world.canExist x := by
  cases v with
  | history _ => exact fun h => sample_being_laws.actual_real x h.1
  | separated => exact fun h => sample_being_laws.actual_real x h.1
  | secondTree => rintro (h | rfl)
                  · exact sample_being_laws.actual_real _ h
                  · simp [world, withSecondTree, sample]

private theorem efficient_endpoints {c x : Topic} (edge : v.world.produces c x) :
    v.world.existsHere c ∧ v.world.existsHere x ∧ v.world.producible x := by
  have base (e : sample.produces c x) :=
    And.intro (sampleTotalityLaws.actualProducer c x e) (sample_being_laws.production c x e)
  cases v with
  | history t =>
    obtain ⟨e, atFruit⟩ := edge
    obtain ⟨producer, actual, can⟩ := base e
    have noFruit : c ≠ .fruit := by rintro rfl; simp [sample] at e
    exact ⟨⟨producer, fun eq => (noFruit eq).elim⟩, ⟨actual, fun eq => (atFruit eq).1⟩, can⟩
  | separated =>
    obtain ⟨e, sourcePresent, termPresent⟩ := edge
    obtain ⟨producer, actual, can⟩ := base e
    exact ⟨⟨producer, sourcePresent⟩, ⟨actual, termPresent⟩, can⟩
  | secondTree =>
    rcases edge with old | ⟨rfl, rfl⟩
    · obtain ⟨producer, actual, can⟩ := base old
      exact ⟨Or.inl producer, Or.inl actual, can⟩
    · simp [world, withSecondTree, sample]

private theorem supply : ImmediateSupply v.world where
  first := by cases v <;> simp [Unproduced, world, Change.atTime, withSecondTree, separatedQuantity, sample]
  actualProducer _ _ edge := (efficient_endpoints v edge).1
  supplies x actual other := by
    cases v <;> cases x <;> simp_all [world, Change.atTime, withSecondTree, separatedQuantity, sample]

private theorem correspondence (c x : Topic) : v.world.properCause c x ↔ v.world.dependsOn x c := by
  cases v <;> cases c <;> cases x <;>
    simp [world, World.properCause, Change.atTime, withSecondTree, separatedQuantity, sample]

def communication : Communication v.world where
  principle := v.world.properCause
  givesBeing c x := v.world.dependsOn x c
  characterizes c x := ⟨fun h => ⟨h, (correspondence v c x).mp h⟩, And.left⟩
  reception _ _ := Iff.rfl
  origin c x := (correspondence v c x).mpr

/-- The time-indexed case uses the actual joint exercises of the change model.
    In the two alternative readings a term labels its modeled production. -/
def exercises : (v : Situation) → Exercises v.world (Change.Exercise ⊕ Topic)
  | .history t => {
      proceedsFrom := Sum.elim Change.proceedsFrom (fun _ _ => False)
      effect := Sum.elim Change.term id
      occurs := Sum.elim (fun k => Change.occurs k t) (fun _ => False)
      realizes := fun c x => by
        rw [show (history t).world = Change.atTime t from rfl, Change.efficient_iff_exercised]
        constructor
        · rintro ⟨k,h,src,dst⟩
          exact ⟨.inl k,h,src,dst⟩
        · rintro ⟨k,h,src,dst⟩
          cases k with
          | inl k => exact ⟨k,h,src,dst⟩
          | inr _ => exact False.elim h }
  | v => {
      proceedsFrom := Sum.elim (fun _ _ => False) (fun k c => v.world.produces c k)
      effect := Sum.elim Change.term id
      occurs := Sum.elim (fun _ => False) (fun k => ∃ c, v.world.produces c k)
      realizes := fun c x => by
        constructor
        · intro h
          exact ⟨.inr x, ⟨c,h⟩, h, rfl⟩
        · rintro ⟨k,h,src,dst⟩
          cases k with
          | inl _ => exact False.elim h
          | inr _ => exact dst ▸ src }

private theorem attributes : AttributeLaws v.world (illustration v.world) where
  undivided x hx := by
    have real := actual_real v x hx
    cases v <;> cases x <;> simp_all [illustration, world, Change.atTime, withSecondTree, separatedQuantity, sample]
  continuum := ⟨.quantity, by cases v <;> simp [world, Change.atTime, withSecondTree, separatedQuantity, sample], rfl⟩
  knowable x h := ⟨.god, actual_real v x h, rfl⟩
  perfection x h := ⟨x, h, Or.inl rfl⟩
  bearer _ _ h := h.1
  suitability x h := ⟨x, h, Or.inl rfl⟩

def system : System v.world (illustration v.world) (Change.Exercise ⊕ Topic) where
  communication := communication v
  actions := exercises v
  actualProducer c x edge := (efficient_endpoints v (c := c) (x := x) edge).1
  common := (supply v).common
  attributes := attributes v
  scope := static_subject v ▸ sampleSystem.scope
  catalogue := by cases v <;> exact sampleSystem.catalogue
  actualReal := actual_real v
  aptitudeReal := by rw [static_producible, static_real]; exact sampleSystem.aptitudeReal
  intelligibility := by cases v <;> exact sampleSystem.intelligibility
  firstActual := by cases v <;> simp [world, Change.atTime, withSecondTree, separatedQuantity, sample]
  firstUnproducible := by cases v <;> exact sampleSystem.firstUnproducible
  production _ _ h := (efficient_endpoints v h).2
  presented := presentedAsBeing
  aptitude := sizeAptitude
  intentional := by cases v <;> exact sample_accident_laws.intentional
  reception f s h := by
    cases v with
    | history _ =>
      obtain ⟨rfl, rfl⟩ := h
      simp [world, Change.atTime, sample, sizeAptitude]
    | secondTree =>
      obtain ⟨rfl, rfl⟩ := h
      simp [world, withSecondTree, sample, sizeAptitude]
    | separated => exact h.elim
  support f s h := by cases v <;> simp_all [world, Change.atTime, withSecondTree, separatedQuantity, sample, and_comm]

end Situation
end Suarez.Integrated
