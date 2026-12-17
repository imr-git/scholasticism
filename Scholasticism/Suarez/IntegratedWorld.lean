import Scholasticism.Suarez.DM_I_1

namespace Suarez

/-- A circumstance assigns a status and relations to each topic under a description. Production runs
    from producer to product. Dependence runs from the dependent thing to its source. The
    relations start out independent so that their connections require premises. -/
structure World (α : Type u) where
  actual : α → Prop
  real : α → Prop
  substance : α → Prop
  immaterial : α → Prop
  categorized : α → Prop
  ofReason : α → Prop
  aggregate : α → Prop
  direct : α → Prop
  producible : α → Prop
  intelligible : α → Prop  -- conceived as possible
  god : α
  material : α → α → Prop
  formal : α → α → Prop
  efficient : α → α → Prop
  finalCause : α → α → Prop
  inheres : α → α → Prop
  dependsOn : α → α → Prop

variable {α : Type u} (w : World α)

def World.subject : SubjectMatter α where
  direct := w.direct
  realBeing := w.real
  beingOfReason := w.ofReason
  mereAggregate := w.aggregate
  substance := w.substance
  immaterial := w.immaterial
  inCategory := w.categorized
  god := w.god

def World.potentialOnly (x : α) : Prop := w.real x ∧ ¬ w.actual x

/-- A circumstance assigns a status and relations to each topic under a description. Production runs
    from producer to product. Dependence runs from the dependent thing to its source. The
    relations start out independent so that their connections require premises. -/
def World.properCause (x y : α) : Prop :=
  (w.material x y ∨ w.formal x y) ∨ w.efficient x y ∨ w.finalCause x y

/-- Existence and representation at the stage described by `w`. The domain includes
    objects of thought. Quantifying over a topic never suffices for `existsHere`.
    `canExist` expresses aptitude for existence and applies to actual entities as well. -/
@[simp] abbrev World.existsHere := w.actual
@[simp] abbrev World.canExist := w.real
@[simp] abbrev World.inScope := w.direct
@[simp] abbrev World.isThoughtConstruct := w.ofReason
@[simp] abbrev World.conceivedAsPossible := w.intelligible

/-- Material support includes both the matter of a composite and the bearer of a
    particular feature. A form determines what something is or how it is qualified.
    An end can explain a process without being an agent or a conscious intention. -/
@[simp] abbrev World.materiallySupports := w.material
@[simp] abbrev World.givesFormTo := w.formal
@[simp] abbrev World.produces := w.efficient
@[simp] abbrev World.isEndFor := w.finalCause
@[simp] abbrev World.isBorneBy := w.inheres

@[simp] abbrev World.merelyPossible := w.potentialOnly

namespace Integrated

inductive Topic where
  | god | tree | fruit | quantity | possibleTree | blindness | heap
  deriving DecidableEq

/-- The tree produces the fruit and bears this particular size. The second tree could exist. Blindness
    is considered as a lack, and the heap as a collection whose members have merely been grouped
    together. -/
def sample : World Topic where
  actual x := x = .god ∨ x = .tree ∨ x = .fruit ∨ x = .quantity
  real x := x ≠ .blindness ∧ x ≠ .heap
  substance x := x = .god ∨ x = .tree ∨ x = .fruit ∨ x = .possibleTree
  immaterial x := x = .god
  categorized x := x = .tree ∨ x = .fruit ∨ x = .quantity ∨ x = .possibleTree
  ofReason x := x = .blindness
  aggregate x := x = .heap
  direct x := x ≠ .blindness ∧ x ≠ .heap
  producible x := x = .tree ∨ x = .fruit ∨ x = .quantity ∨ x = .possibleTree
  intelligible x := x = .tree ∨ x = .fruit ∨ x = .quantity ∨ x = .possibleTree
  god := .god
  material x y := x = .tree ∧ y = .quantity
  formal _ _ := False
  efficient x y := (x = .god ∧ (y = .tree ∨ y = .fruit ∨ y = .quantity)) ∨
    (x = .tree ∧ y = .fruit)
  finalCause _ _ := False
  inheres x y := x = .quantity ∧ y = .tree
  dependsOn y x := (x = .god ∧ (y = .tree ∨ y = .fruit ∨ y = .quantity)) ∨
    (x = .tree ∧ (y = .fruit ∨ y = .quantity))

end Integrated
end Suarez
