import Scholasticism.Suarez.IntegratedCircumstances

namespace Suarez.Integrated.Regress

/-- DM XXIX.1 §§29–31. The link index measures causal position at a single
    circumstance. A link at a larger index produces the links at smaller indices. -/
inductive Item where
  | source | link (index : Nat) | magnitude | possible | lack | heap
  deriving DecidableEq

open Item

private def realTopic (x : Item) := x ≠ lack ∧ x ≠ heap
private def actual (x : Item) := realTopic x ∧ x ≠ possible

/-- Every link contributes to the same effect. Higher links also produce all
    lower links. The source supplies every actual item other than itself. -/
def produces : Item → Item → Prop
  | source, x => actual x ∧ x ≠ source
  | link m, link n => n < m
  | link _, magnitude => True
  | _, _ => False

private def bearsSize (feature bearer : Item) := feature = magnitude ∧ bearer = link 0

def world : World Item where
  actual := actual
  real := realTopic
  substance x := realTopic x ∧ x ≠ magnitude
  immaterial x := x = source
  categorized x := realTopic x ∧ x ≠ source
  ofReason x := x = lack
  aggregate x := x = heap
  direct := realTopic
  producible x := realTopic x ∧ x ≠ source
  intelligible x := realTopic x ∧ x ≠ source
  god := source
  material c x := bearsSize x c
  formal _ _ := False
  efficient := produces
  finalCause _ _ := False
  inheres := bearsSize
  dependsOn x c := bearsSize x c ∨ produces c x

private theorem endpoints {c x : Item} (edge : produces c x) :
    actual c ∧ actual x ∧ x ≠ source := by
  cases c <;> cases x <;> simp_all [produces, actual, realTopic]

private def supply : ImmediateSupply world where
  first := by
    rintro ⟨c, edge⟩
    exact (endpoints edge).2.2 rfl
  actualProducer _ _ edge := (endpoints edge).1
  supplies _ present other := And.intro present other

def attributes : Attributes Item where
  divided _ := False
  divisible x := x = magnitude
  representableTo x i := realTopic x ∧ i = source
  fittingPerfection x p := actual x ∧ p = x
  suitedTo x y := actual x ∧ y = x

/-- One productive act per produced item, with all its producers participating.
    The item serving as its index specifies the effect of the act. -/
def model : System world attributes Item where
  communication := {
    principle := world.properCause
    givesBeing := fun c x => world.dependsOn x c
    characterizes := by simp [World.properCause, world]
    reception := fun _ _ => Iff.rfl
    origin := by simp [World.properCause, world] }
  actions := {
    proceedsFrom := fun k c => produces c k
    effect := id
    occurs := fun k => ∃ c, produces c k
    realizes := fun c x => ⟨fun h => ⟨x, ⟨c, h⟩, h, rfl⟩, fun ⟨_, _, h, eq⟩ => eq ▸ h⟩ }
  actualProducer := supply.actualProducer
  common := supply.common
  attributes := {
    undivided := by simp [attributes]
    continuum := ⟨magnitude, by simp [world, actual, realTopic], rfl⟩
    knowable := fun x h => ⟨source, h.1, rfl⟩
    perfection := fun x h => ⟨x, h, rfl⟩
    bearer := fun _ _ h => h.1
    suitability := fun x h => ⟨x, h, rfl⟩ }
  scope := {
    god_direct := by simp [World.subject, world, realTopic]
    god_substance := by simp [World.subject, world, realTopic]
    god_outside_categories := by simp [World.subject, world, realTopic]
    real_accident := ⟨magnitude, by simp [World.subject, world, realTopic],
      by simp [World.subject, world, realTopic]⟩
    mere_aggregate := ⟨heap, rfl, by simp [World.subject, world, realTopic]⟩ }
  catalogue := ⟨.realBeing, fun _ => Iff.rfl⟩
  actualReal _ h := h.1
  aptitudeReal _ h := h.1
  intelligibility _ h := h
  firstActual := by simp [World.subject, world, actual, realTopic]
  firstUnproducible h := h.2 rfl
  production _ _ h := ⟨(endpoints h).2.1, (endpoints h).2.1.1, (endpoints h).2.2⟩
  presented x := x = lack
  aptitude := bearsSize
  intentional x := by cases x <;> simp [world, realTopic]
  reception := by
    intro f b h
    obtain ⟨rfl, rfl⟩ := h
    simp [world, actual, realTopic, bearsSize]
  support _ _ h := h

theorem links_are_intermediate (n : Nat) :
    world.produces source (link n) ∧ world.produces (link (n + 1)) (link n) ∧
      world.produces (link n) magnitude := by
  simp [world, produces, actual, realTopic]

theorem production_is_strict :
    (∀ x, ¬ world.produces x x) ∧
    (∀ a b c, world.produces a b → world.produces b c → world.produces a c) := by
  constructor
  · intro x
    cases x <;> simp [world, produces]
  · intro a b c ab bc
    cases a with
    | source => exact (endpoints bc).2
    | link m =>
      cases b <;> cases c <;> simp_all [world, produces]
      omega
    | magnitude | possible | lack | heap =>
      cases b <;> simp [world, produces] at ab

/-- Well-foundedness would give the set of links a member with no producer
    among the links. Its successor in the indexing is always such a producer. -/
theorem rooted_but_not_wellFounded :
    (∃! g, world.existsHere g ∧ Unproduced world g) ∧
    (∀ x, world.existsHere x → ProductionPath world source x) ∧ ¬ WellFounded world.produces := by
  obtain ⟨reaches, unique⟩ := source_identification model
  refine ⟨⟨source, ⟨model.firstActual, supply.first⟩, fun x hx => (unique x hx.1).1 hx.2⟩, reaches, ?_⟩
  intro wf
  have excludes (x : Item) : ∀ n, x ≠ link n := by
    induction x using wf.induction with
    | h x ih =>
      rintro n rfl
      exact ih (link (n + 1)) (links_are_intermediate n).2.1 (n + 1) rfl
  exact excludes (link 0) 0 rfl

/-- The existing finite interpretation also has a first source. Its production
    edges strictly increase this finite rank from source to product. -/
theorem sample_production_wellFounded : WellFounded sample.produces := by
  let rank : Topic → Nat := fun x => match x with
    | .god => 0
    | .tree => 1
    | _ => 2
  apply Subrelation.wf (r := fun c e => rank c < rank e) _ (measure rank).wf
  intro c e edge
  cases c <;> cases e <;> simp_all [sample, rank]

end Suarez.Integrated.Regress
