import Scholasticism.Suarez.IntegratedConstitution
import Scholasticism.Suarez.Substances30
import Scholasticism.Suarez.Substances34
import Scholasticism.Suarez.Substances35
import Scholasticism.Suarez.Substances38
import Scholasticism.Suarez.Substances39

namespace Suarez.Integrated

variable {α : Type u} {τ : Type v} {W : World α}

inductive DivineConsideration where | possible | vision

/-- The two considerations qualify the objects of one divine knowledge (XXX.15).
    Stages index creaturely histories. The visibility of an event to eternity
    does not depend on its occurrence at the stage used by the world record. -/
structure IntellectualOrder (W : World α) (τ : Type v) where
  now : τ
  present : τ → α → Prop
  current : ∀ x, present now x ↔ W.existsHere x
  withinPower : α → Prop
  knows : DivineConsideration → α → Prop
  powerScope : ∀ x, W.producible x → withinPower x
  simpleIntelligence : ∀ x, withinPower x → knows .possible x
  visionRange : ∀ x, knows .vision x ↔ ∃ t, present t x
  intellectual : α → Prop
  ownSubsistence : α → Prop
  communicatedAsNature : α → Prop
  termination : ∀ x, ownSubsistence x → ¬ communicatedAsNature x

namespace IntellectualOrder

variable (I : IntellectualOrder W τ)

/-- First created substance and supposit are considered among singular individual
    topics. Incommunicability applies to the subject's substantial subsistence. -/
def firstCreated (x : α) : Prop := W.existsHere x ∧ W.substance x ∧ x ≠ W.god ∧ I.ownSubsistence x

def createdPerson (x : α) : Prop :=
  (I.firstCreated x ∧ ¬ I.communicatedAsNature x) ∧ I.intellectual x

theorem actual_created_intellectual_person {a : α} (first : I.firstCreated a) (mind : I.intellectual a) :
    I.createdPerson a ∧ W.existsHere a ∧ I.knows .vision a := by
  have person := DMXXXIV.created_first_substance_and_person I.firstCreated I.firstCreated
    (fun x => ¬ I.communicatedAsNature x) (fun x => I.firstCreated x ∧ ¬ I.communicatedAsNature x)
    I.createdPerson I.intellectual a Iff.rfl (fun f => I.termination a f.2.2.2) Iff.rfl Iff.rfl
  exact ⟨person.2.mpr ⟨first, mind⟩, first.1, (I.visionRange a).mpr ⟨I.now, (I.current a).mpr first.1⟩⟩

/-- XXX.15. A possible spiritual creature can be considered under divine power
    independently of whether it occurs. A future actual creature is already an
    object of vision in this sense. Its later existence does not make it actual now. -/
theorem possible_and_realized_objects {p : α} (can : W.producible p) :
    I.knows .possible p ∧
    ((¬ ∃ t, I.present t p) → ¬ I.knows .vision p ∧ ¬ W.existsHere p ∧ ¬ I.createdPerson p) ∧
    (∀ t, I.present t p → I.knows .vision p) := by
  have knowledge := DMXXX.one_knowledge_of_possibles_and_actuals W.producible
    (fun x => ∃ t, I.present t x) (fun x => ∃ t, I.present t x) (fun _ x => I.withinPower x)
    (fun _ x => I.knows .possible x) (fun _ x => I.knows .vision x) W.god
    I.powerScope I.simpleIntelligence (fun _ => id) (fun x => (I.visionRange x).mpr)
  refine ⟨knowledge.1 p can, ?_, fun t occurs => knowledge.2 p ⟨t, occurs⟩⟩
  intro never
  have absent := fun (actual : W.existsHere p) => never ⟨I.now, (I.current p).mpr actual⟩
  exact ⟨fun vision => never ((I.visionRange p).mp vision), absent, fun person => absent person.1.1.1⟩

end IntellectualOrder

/-- A received representation can present its object under a common characteristic
    or exhibit its proper nature. Relational content can present an accident as
    belonging to a specified subject. -/
structure Reception (α : Type u) where
  receives : α → α → Prop
  represents : α → α → Prop
  exactImage : α → α → Prop
  sensible : α → Prop
  presentsInherence : α → α → α → Prop

namespace Reception
variable (R : Reception α)

def apprehends (i x : α) : Prop := ∃ k, R.receives i k ∧ R.represents k x

def common (i x : α) : Prop :=
  ∃ k y, R.receives i k ∧ R.represents k x ∧ R.represents k y ∧ y ≠ x

def graspsQuiddityThroughSenses (i x : α) : Prop :=
  ∃ k, R.receives i k ∧ R.sensible k ∧ R.exactImage k x

def asAccidentOf (i a s : α) : Prop := ∃ k, R.receives i k ∧ R.presentsInherence k a s ∧
  R.represents k a ∧ R.represents k s

/-- XXXV.2. A common concept reaches a separate substance even when no sensible
    likeness displays its specific nature to the embodied knower. -/
theorem common_knowledge_of_spirit {i a : α} (grasp : R.common i a)
    (unpictured : ∀ k, R.sensible k → ¬ R.exactImage k a) :
    ¬ R.graspsQuiddityThroughSenses i a ∧ R.apprehends i a :=
  DMXXXV.knowledge_in_the_embodied_state R.graspsQuiddityThroughSenses R.exactImage R.common
    R.apprehends R.sensible i a (fun ⟨k, _, hs, he⟩ => ⟨k, hs, he⟩) unpictured grasp
    (fun _ _ ⟨k, _, received, represents, _, _⟩ => ⟨k, received, represents⟩)

/-- XXXVIII.2. First perception of a concrete quality can precede understanding
    of its bearer as substance. A representation of this very inherence would
    have to present that bearer. -/
theorem first_perception_of_an_accident {i a s : α} (relation : W.isBorneBy a s)
    (perception : ∃ k, R.receives i k ∧ R.sensible k ∧ R.represents k a)
    (prior : ¬ R.apprehends i s) : W.isBorneBy a s ∧ R.apprehends i a ∧ ¬ R.asAccidentOf i a s := by
  refine ⟨relation, DMXXXVIII.orders_of_knowing_substance_and_accident
    (fun j b _ => R.asAccidentOf j b s) (fun j b _ => R.apprehends j b)
    (fun j b _ => ∃ k, R.receives j k ∧ R.sensible k ∧ R.represents k b)
    (fun j b _ => R.apprehends j b) i a s i ?_ perception prior ?_⟩
  · exact fun _ ⟨k, rec, _, _, subj⟩ => ⟨k, rec, subj⟩
  · exact fun _ ⟨k, rec, _, obj⟩ => ⟨k, rec, obj⟩

end Reception

/-- Two kinds of real bodily accidents in the example. The same material/spiritual
    division crosses their categorical genera (XXXIX.1 §19). -/
inductive AccidentGenus where | quantity | quality deriving DecidableEq

theorem bodily_character_does_not_determine_genus (genus : α → Option AccidentGenus)
    {q k : α} (qg : genus q = some .quantity) (kg : genus k = some .quality)
    (qm : ¬ W.immaterial q) (km : ¬ W.immaterial k) :
    ¬ (∀ x y i j, ¬ W.immaterial x → ¬ W.immaterial y → genus x = some i → genus y = some j → i = j) := by
  let tag : AccidentGenus → α
    | .quantity => q
    | .quality => k
  let has := fun x t => ∃ g, genus x = some g ∧ t = tag g
  have other : q ≠ k := by
    intro h
    cases h
    simp [qg] at kg
  have result := DMXXXIX.categorical_immediacy_with_crosscutting_divisions has
    (fun x y => ¬ W.immaterial x ∧ ¬ W.immaterial y) q k q k
    ⟨.quantity, qg, rfl⟩ ⟨.quality, kg, rfl⟩ other ⟨qm, km⟩
  intro determines
  exact result fun x y _ _ pair ⟨i, hi, ei⟩ ⟨j, hj, ej⟩ =>
    ei.trans ((congrArg tag (determines x y i j pair.1 pair.2 hi hj)).trans ej.symm)

/-- This reading extends the natural-body model with a created spirit, a spirit
    which never occurs in the illustrated history, a spirit present later, an
    embodied observer, and two representations available to that observer. -/
inductive MindTopic where
  | body (x : BodyTopic) | spirit | possibleSpirit | laterSpirit | observer | commonMark | senseImage
  deriving DecidableEq

namespace MindTopic

def liftPred (P : BodyTopic → Prop) (Q : MindTopic → Prop) : MindTopic → Prop
  | .body x => P x
  | x => Q x

def liftRel (R : BodyTopic → BodyTopic → Prop) : MindTopic → MindTopic → Prop
  | .body x, .body y => R x y
  | _, _ => False

def made (x y : MindTopic) : Prop := liftRel BodyTopic.naturalWorld.produces x y ∨
  (x = body (.old .god) ∧ (y = spirit ∨ y = observer ∨ y = commonMark ∨ y = senseImage))

def mindWorld : World MindTopic where
  actual := liftPred BodyTopic.naturalWorld.existsHere (fun x => x ≠ possibleSpirit ∧ x ≠ laterSpirit)
  real := liftPred BodyTopic.naturalWorld.canExist (fun _ => True)
  substance := liftPred BodyTopic.naturalWorld.substance (fun x => x ≠ commonMark ∧ x ≠ senseImage)
  immaterial := liftPred BodyTopic.naturalWorld.immaterial (fun x => x ≠ observer ∧ x ≠ senseImage)
  categorized := liftPred BodyTopic.naturalWorld.categorized (fun _ => True)
  ofReason := liftPred BodyTopic.naturalWorld.isThoughtConstruct (fun _ => False)
  aggregate := liftPred BodyTopic.naturalWorld.aggregate (fun _ => False)
  direct := liftPred BodyTopic.naturalWorld.inScope (fun _ => True)
  producible := liftPred BodyTopic.naturalWorld.producible (fun _ => True)
  intelligible := liftPred BodyTopic.naturalWorld.conceivedAsPossible (fun _ => True)
  god := body (.old .god)
  material x y := liftRel BodyTopic.naturalWorld.materiallySupports x y ∨
    (x = observer ∧ (y = commonMark ∨ y = senseImage))
  formal := liftRel BodyTopic.naturalWorld.givesFormTo
  efficient := made
  finalCause := liftRel BodyTopic.naturalWorld.isEndFor
  inheres x y := liftRel BodyTopic.naturalWorld.isBorneBy x y ∨
    ((x = commonMark ∨ x = senseImage) ∧ y = observer)
  dependsOn y x := liftRel BodyTopic.naturalWorld.dependsOn y x ∨ made x y ∨
    ((y = commonMark ∨ y = senseImage) ∧ x = observer)

def occurs (t : Bool) (x : MindTopic) : Prop := mindWorld.existsHere x ∨ (t = true ∧ x = laterSpirit)

def spiritsOrHuman (x : MindTopic) : Prop :=
  x = spirit ∨ x = possibleSpirit ∨ x = laterSpirit ∨ x = observer

def mindOrder : IntellectualOrder mindWorld Bool where
  now := false
  present := occurs
  current := by simp [occurs]
  withinPower := mindWorld.producible
  knows
    | .possible, x => mindWorld.producible x
    | .vision, x => ∃ t, occurs t x
  powerScope _ := id
  simpleIntelligence _ := id
  visionRange _ := Iff.rfl
  intellectual := spiritsOrHuman
  ownSubsistence x := spiritsOrHuman x ∧ mindWorld.existsHere x
  communicatedAsNature x := x = body .fruitForm
  termination := by
    rintro _ ⟨h, _⟩ rfl
    simp [spiritsOrHuman] at h

def mentalReception : Reception MindTopic where
  receives i k := i = observer ∧ (k = commonMark ∨ k = senseImage)
  represents k x := (k = commonMark ∧ spiritsOrHuman x) ∨ (k = senseImage ∧ x = body .warmth)
  exactImage k x := k = senseImage ∧ x = body .warmth
  sensible k := k = senseImage
  presentsInherence _ _ _ := False

def physicalGenus : MindTopic → Option AccidentGenus
  | .body (.old .quantity) => some .quantity
  | .body .warmth => some .quality
  | _ => none

theorem spirits_distinguished_in_one_world :
    mindOrder.createdPerson spirit ∧ mindWorld.substance spirit ∧ mindWorld.immaterial spirit ∧ mindWorld.produces mindWorld.god spirit ∧
    mindWorld.merelyPossible possibleSpirit ∧ mindOrder.knows .possible possibleSpirit ∧
    ¬ mindOrder.knows .vision possibleSpirit ∧ ¬ mindOrder.createdPerson possibleSpirit ∧
    mindWorld.merelyPossible laterSpirit ∧ mindOrder.knows .vision laterSpirit ∧
    mentalReception.apprehends observer spirit ∧ ¬ mentalReception.graspsQuiddityThroughSenses observer spirit := by
  have first : mindOrder.firstCreated spirit := by
    simp [IntellectualOrder.firstCreated, mindOrder, mindWorld, liftPred, spiritsOrHuman]
  have person := mindOrder.actual_created_intellectual_person first (Or.inl rfl)
  have never := mindOrder.possible_and_realized_objects (p := possibleSpirit) (by trivial)
  have absent := never.2.1 (by simp [mindOrder, occurs, mindWorld, liftPred])
  have future := mindOrder.possible_and_realized_objects (p := laterSpirit) (by trivial)
  have seen := future.2.2 true (Or.inr ⟨rfl, rfl⟩)
  have common : mentalReception.common observer spirit :=
    ⟨commonMark, observer, ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inl rfl⟩,
      Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩, by decide⟩
  have human := mentalReception.common_knowledge_of_spirit common (by simp [mentalReception])
  exact ⟨person.1, first.2.1, by simp [mindWorld, liftPred], Or.inr ⟨rfl, Or.inl rfl⟩, ⟨by trivial, absent.2.1⟩, never.1, absent.1, absent.2.2,
    ⟨by trivial, by simp [mindWorld, liftPred]⟩, seen, human.2, human.1⟩

theorem embodied_observer_and_bodily_accidents :
    (mentalReception.apprehends observer (body .warmth) ∧
      ¬ mentalReception.asAccidentOf observer (body .warmth) (body (.old .fruit))) ∧
    ¬ (∀ x y i j, ¬ mindWorld.immaterial x → ¬ mindWorld.immaterial y →
      physicalGenus x = some i → physicalGenus y = some j → i = j) := by
  have first := mentalReception.first_perception_of_an_accident (W := mindWorld)
    (i := observer) (a := body .warmth) (s := body (.old .fruit))
    (Or.inl (Or.inr ⟨rfl, rfl⟩))
    ⟨senseImage, ⟨rfl, Or.inr rfl⟩, rfl, Or.inr ⟨rfl, rfl⟩⟩
    (by simp [Reception.apprehends, mentalReception, spiritsOrHuman])
  exact ⟨first.2, bodily_character_does_not_determine_genus physicalGenus
    (q := body (.old .quantity)) (k := body .warmth) rfl rfl (by simp [mindWorld, liftPred, BodyTopic.naturalWorld, BodyTopic.liftPred, sample])
      (by simp [mindWorld, liftPred, BodyTopic.naturalWorld, BodyTopic.liftPred])⟩

end MindTopic
end Suarez.Integrated
