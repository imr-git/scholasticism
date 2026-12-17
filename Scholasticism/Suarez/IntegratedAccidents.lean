import Scholasticism.Suarez.IntegratedWorld
import Scholasticism.Suarez.AccidentsXLIX
import Scholasticism.Suarez.AccidentsLIV

namespace Suarez.Integrated

variable {α : Type u} {W : World α} {apt : α → α → Prop} {presented : α → Prop}

/-- XIV.1 §§1–5, XXXVII.2 §§2–10 and LIV.1 §§4–6. A particular feature can be suited to a bearer.
    Being represented as an entity is a separate condition that can also hold of things capable of
    existence. -/
structure AccidentLaws (W : World α) (apt : α → α → Prop) (presented : α → Prop) : Prop where
  actual_real : ∀ x, W.existsHere x → W.canExist x
  scope : Adequate W.inScope W.canExist
  intentional : ∀ x, W.isThoughtConstruct x ↔ presented x ∧ ¬ W.canExist x
  reception : ∀ f s, W.isBorneBy f s → W.existsHere f ∧ W.existsHere s ∧ ¬ W.substance f ∧ apt f s
  support : ∀ f s, W.isBorneBy f s → W.materiallySupports s f
  material_dependence : ∀ f s, W.materiallySupports s f → W.dependsOn f s

/-- A bearer provides material support for its particular feature. The feature itself falls within the
    direct subject matter of metaphysics. -/
theorem inhering_accident_and_subject (L : AccidentLaws W apt presented) {f s : α}
    (received : W.isBorneBy f s) :
    W.inScope f ∧ ¬ W.substance f ∧ apt f s ∧ W.existsHere s ∧
    W.materiallySupports s f ∧ W.properCause s f ∧ W.dependsOn f s ∧ ¬ W.isThoughtConstruct f := by
  obtain ⟨actual, subject, accidental, fit⟩ := L.reception f s received
  have real := L.actual_real f actual
  have material := L.support f s received
  exact ⟨(L.scope f).mp real, accidental, fit, subject, material, Or.inl (Or.inl material),
    L.material_dependence f s material, fun thought => ((L.intentional f).mp thought).2 real⟩

/-- II.4 §§9–12 and LIV.1 §§4–10. A possible tree and a lack can both be objects of thought. The tree
    belongs in scope. The lack, considered as if it were itself an entity, cannot be a particular
    feature borne by a subject. -/
theorem possible_and_privative_in_world (L : AccidentLaws W apt presented) {p r : α}
    (possible : W.merelyPossible p) (privation : W.isThoughtConstruct r) :
    W.inScope p ∧ ¬ W.isThoughtConstruct p ∧ ¬ W.inScope r ∧ (∀ s, ¬ W.isBorneBy r s) := by
  let senses : SensesOfBeing α := ⟨W.canExist, W.existsHere, L.actual_real⟩
  obtain ⟨inScope, excluded, realKind⟩ := Accidents.possible_and_intentional_objects
    senses presented W.inScope L.scope (possible := p) (fiction := r) possible
    ((L.intentional r).mp privation)
  refine ⟨inScope, fun fictitious => realKind ((L.intentional p).mp fictitious), excluded, ?_⟩
  exact fun s h => excluded (inhering_accident_and_subject L h).1

/-- XXXVII.2 §§9–10 and XLIX.3 §§4–7. A feature can remain suited to an absent bearer. Actually
    undergoing a change requires a bearer that exists. -/
theorem aptitude_without_subject (L : AccidentLaws W apt presented) {f s : α}
    (fit : apt f s) (absent : ¬ W.existsHere s)
    (passion receivedProduction : α → α → Prop)
    (production : ∀ x y, passion x y → receivedProduction x y)
    (receipt : ∀ x y, receivedProduction x y → W.isBorneBy x y) :
    apt f s ∧ ¬ W.isBorneBy f s ∧ ¬ passion f s := by
  have noInherence : ¬ W.isBorneBy f s := fun inh => absent (L.reception f s inh).2.1
  have noPassion := Accidents.dm_49_3_passion_requires_actual_inherence
    (fun x => passion x s) (fun x => receivedProduction x s) (fun x => W.isBorneBy x s)
    (fun x => apt x s ∧ ¬ W.isBorneBy x s) f (production f s) (receipt f s) And.right
  exact ⟨fit, noInherence, noPassion ⟨fit, noInherence⟩⟩

/-- The predicates retain their extensions when the tree ceases to exist.
    The heap here is considered merely as an aggregate. -/
def sizeAptitude (f s : Topic) : Prop := f = .quantity ∧ s = .tree
def presentedAsBeing (x : Topic) : Prop := x ≠ .heap

theorem sample_accident_laws : AccidentLaws sample sizeAptitude presentedAsBeing where
  actual_real x := by cases x <;> simp [sample]
  scope _ := Iff.rfl
  intentional x := by cases x <;> simp [sample, presentedAsBeing]
  reception f s := by rintro ⟨rfl, rfl⟩; simp [sample, sizeAptitude]
  support _ _ := And.symm
  material_dependence f s := by rintro ⟨rfl, rfl⟩; simp [sample]

theorem quantity_possible_tree_and_blindness :
    sample.materiallySupports .tree .quantity ∧ sample.properCause .tree .quantity ∧
    sample.dependsOn .quantity .tree ∧ sample.inScope .quantity ∧
    sample.inScope .possibleTree ∧ ¬ sample.isThoughtConstruct .possibleTree ∧
    ¬ sample.inScope .blindness ∧ (∀ s, ¬ sample.isBorneBy .blindness s) := by
  have h := inhering_accident_and_subject sample_accident_laws
    (f := .quantity) (s := .tree) ⟨rfl, rfl⟩
  have objects := possible_and_privative_in_world sample_accident_laws
    (p := .possibleTree) (r := .blindness) (by simp [World.potentialOnly, sample]) rfl
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.1, objects⟩

/-- In this interpretation God sustains a particular size after its tree ceases to exist. The tree
    illustrates the separation argument of XXXI.11, XXXVII.2 and XL.2. -/
def separatedQuantity : World Topic := { sample with
  actual := fun x => sample.existsHere x ∧ x ≠ .tree
  material := fun _ _ => False
  inheres := fun _ _ => False
  efficient := fun x y => sample.produces x y ∧ x ≠ .tree ∧ y ≠ .tree
  dependsOn := fun x y => sample.dependsOn x y ∧ x ≠ .tree ∧ y ≠ .tree }

theorem separated_accident_laws : AccidentLaws separatedQuantity sizeAptitude presentedAsBeing where
  actual_real x h := sample_accident_laws.actual_real x h.1
  scope := sample_accident_laws.scope
  intentional := sample_accident_laws.intentional
  reception _ _ h := h.elim
  support _ _ h := h.elim
  material_dependence _ _ h := h.elim

theorem separated_quantity_keeps_its_aptitude
    (passion receivedProduction : Topic → Topic → Prop)
    (production : ∀ x y, passion x y → receivedProduction x y)
    (receipt : ∀ x y, receivedProduction x y → separatedQuantity.isBorneBy x y) :
    sample.isBorneBy .quantity .tree ∧ separatedQuantity.existsHere .quantity ∧
    separatedQuantity.produces .god .quantity ∧ ¬ separatedQuantity.existsHere .tree ∧
    sizeAptitude .quantity .tree ∧ ¬ separatedQuantity.isBorneBy .quantity .tree ∧
    ¬ passion .quantity .tree := by
  have absent : ¬ separatedQuantity.existsHere .tree := by simp [separatedQuantity]
  have remaining := aptitude_without_subject separated_accident_laws
    (f := .quantity) (s := .tree) ⟨rfl, rfl⟩ absent passion receivedProduction production receipt
  exact ⟨⟨rfl, rfl⟩, by simp [separatedQuantity, sample],
    by simp [separatedQuantity, sample], absent, remaining⟩

end Suarez.Integrated
