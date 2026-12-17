import Mathlib.Init.Logic
import Scholasticism.Suarez.IntegratedWorld
import Scholasticism.Suarez.CausesXII
import Scholasticism.Suarez.CausesXVII
import Scholasticism.Suarez.Substances29

namespace Suarez.Integrated

variable {α : Type u} {w : World α}

/-- XII.2. Dependence is a relation between a recipient and a source of its existence. These premises
    relate it to the four roles a source can occupy. -/
structure Communication (w : World α) where
  principle : α → α → Prop
  givesBeing : α → α → Prop
  characterizes : ∀ x y, w.properCause x y ↔ principle x y ∧ givesBeing x y
  reception : ∀ x y, w.dependsOn y x ↔ givesBeing x y
  origin : ∀ x y, givesBeing x y → principle x y

theorem proper_cause_iff_received_dependence (c : Communication w) (x y : α) :
    w.properCause x y ↔ w.dependsOn y x :=
  Causes.dm_12_02_communication_and_dependence w.properCause c.principle c.givesBeing
    (fun recipient source => c.givesBeing source recipient) w.dependsOn x y
    (c.characterizes x y) id (fun h => ⟨c.origin x y h, h⟩) (c.reception x y)

/-- XII.3. The same object may occupy different roles for different effects. -/
theorem efficient_is_proper {x y : α} (h : w.produces x y) : w.properCause x y :=
  (Causes.dm_12_03_four_causal_roles w.properCause
    (fun a e => w.materiallySupports a e ∨ w.givesFormTo a e) (fun a e => w.produces a e ∨ w.isEndFor a e)
    w.materiallySupports w.givesFormTo w.produces w.isEndFor x y Iff.rfl Iff.rfl Iff.rfl).2
    (Or.inr (Or.inl h))

/-- XVII.1. An action can have a different type from the entities it connects.
    Only an action exercised by a source and terminating in an effect witnesses
    the exercise of efficient causality. -/
structure Actions (w : World α) (Act : Type v) where
  source : Act → α
  effect : Act → α
  occurs : Act → Prop
  realizes : ∀ x e, w.produces x e ↔ ∃ a, occurs a ∧ source a = x ∧ effect a = e

theorem producer_and_received_being {Act : Type v} (a : Actions w Act)
    (c : Communication w) {act : Act} (occurs : a.occurs act) :
    w.produces (a.source act) (a.effect act) ∧ w.properCause (a.source act) (a.effect act) ∧
    w.dependsOn (a.effect act) (a.source act) := by
  have efficient := (a.realizes _ _).2 ⟨act, occurs, rfl, rfl⟩
  have proper := efficient_is_proper efficient
  exact ⟨efficient, proper, (proper_cause_iff_received_dependence c _ _).1 proper⟩

/-- XVII.2. An agent can itself be produced and still act as principal in
    the production of an effect proportionate to its power. Principal and
    instrument are used here in the strict sense of §§17–19. -/
theorem derived_principal_power (proportionate : α → α → Prop) {a e : α}
    (derived : ∃ first, w.produces first a) (acts : w.produces a e)
    (withinPower : proportionate a e) :
    (∃ first, w.produces first a) ∧ (w.produces a e ∧ proportionate a e) ∧
      ¬ (w.produces a e ∧ ¬ proportionate a e) :=
  Causes.dm_17_02_principal_and_instrumental
    (fun x y => w.produces x y ∧ proportionate x y) w.produces proportionate
    (fun x y => w.produces x y ∧ ¬ proportionate x y) (fun x => ∃ first, w.produces first x)
    a e Iff.rfl And.right ⟨derived, acts, withinPower⟩

/-- A finite chain of production, including the chain of length zero from an item to itself. An item
    can have arbitrarily many upstream producers. -/
inductive ProductionPath (w : World α) : α → α → Prop where
  | same (x : α) : ProductionPath w x x
  | step {x y z : α} : w.produces x y → ProductionPath w y z → ProductionPath w x z

def Unproduced (w : World α) (x : α) : Prop := ¬ ∃ y, w.produces y x

def Intermediate (w : World α) (x : α) : Prop :=
  (∃ y, w.produces y x) ∧ ∃ z, w.produces x z

private theorem path_to_unproduced {x z : α} (p : ProductionPath w x z)
    (h : Unproduced w z) : x = z := by
  induction p with
  | same => rfl
  | @step x y z edge _ ih =>
    have eq : y = z := ih h
    exact (h ⟨x, eq ▸ edge⟩).elim

private theorem path_last {x z : α} (p : ProductionPath w x z) :
    x = z ∨ ∃ y, ProductionPath w x y ∧ w.produces y z := by
  induction p with
  | same => exact Or.inl rfl
  | @step x y z edge _ ih =>
    right
    rcases ih with rfl | ⟨last, path, lastEdge⟩
    · exact ⟨x, .same x, edge⟩
    · exact ⟨last, .step edge path, lastEdge⟩

/-- XXIX.1, §§26–29, applied to an actual order or one of its ancestral
    suborders. Collective dependence and the requirement of an external source
    are distinct premises. Every actual efficient producer belongs to the domain
    of actual entities. -/
structure TotalityLaws (w : World α) where
  dependentCollection : (α → Prop) → Prop
  actualProducer : ∀ x e, w.produces x e → w.existsHere x
  fromMembers : ∀ S, (∃ x, S x) → (∀ x, S x → w.existsHere x) →
    (∀ x, S x → ∃ y, w.produces y x) → dependentCollection S
  externalSource : ∀ S, dependentCollection S →
    ∃ c x, ¬ S c ∧ S x ∧ w.produces c x

/-- XXIX.1. Restrict the totality argument to actual ancestors of the chosen
    effect. This excludes an isolated unproduced entity as a witness for a
    different effect. Antecedence here is causal, independent of temporal order. -/
theorem first_source_for (laws : TotalityLaws w) {e : α} (actual : w.existsHere e) :
    ∃ g, w.existsHere g ∧ Unproduced w g ∧ ProductionPath w g e := by
  let group := fun t x => w.existsHere x ∧ ProductionPath w x t
  let sources := fun c t => ∃ x, group t x ∧ w.produces c x
  have found := DMXXIX.the_totality_of_dependent_beings (group e)
    (fun t => laws.dependentCollection (group t)) (fun x t => group t x)
    w.produces sources e ⟨e, actual, .same e⟩ (fun _ => Iff.rfl)
    (fun nonempty allProduced => laws.fromMembers _ nonempty (fun _ hx => hx.1) allProduced)
    (fun dependent => by
      obtain ⟨c, x, outside, member, produces⟩ := laws.externalSource _ dependent
      exact ⟨c, ⟨x, member, produces⟩, outside⟩)
    (fun c causes => by
      obtain ⟨x, hx, edge⟩ := causes
      exact ⟨laws.actualProducer c x edge, ProductionPath.step edge hx.2⟩)
  obtain ⟨g, hg, source⟩ := found
  exact ⟨g, hg.1, source, hg.2⟩

private theorem path_enters_collection {S : α → Prop} {a b : α} (path : ProductionPath w a b) :
    ¬ S a → S b → ∃ c x, ¬ S c ∧ S x ∧ w.produces c x := by
  induction path with
  | same => exact fun outside inside => (outside inside).elim
  | @step x y z edge _ ih =>
    intro outside inside
    by_cases member : S y
    · exact ⟨x, y, outside, member, edge⟩
    · exact ih member inside

/-- Fix the production graph and the actual entities. The XXIX.1 collection predicate
    admits an interpretation exactly when the unproduced sources reach all actual entities. -/
theorem totality_laws_iff_source_reachability
    (actualProducer : ∀ c x, w.produces c x → w.existsHere c) :
    Nonempty (TotalityLaws w) ↔
      ∀ x, w.existsHere x → ∃ r, w.existsHere r ∧ Unproduced w r ∧ ProductionPath w r x := by
  constructor
  · rintro ⟨laws⟩ x actual
    exact first_source_for laws actual
  · intro reached
    refine ⟨{ dependentCollection := fun S => ∃ c x, ¬ S c ∧ S x ∧ w.produces c x
              actualProducer := actualProducer
              fromMembers := ?_
              externalSource := fun _ crossing => crossing }⟩
    rintro S ⟨x, member⟩ actual produced
    obtain ⟨r, _, root, path⟩ := reached x (actual x member)
    exact path_enters_collection path (fun hr => root (produced r hr)) member

/-- If a production edge already includes indirect production, finite reachability
    in the collection theorem can be expressed by equality or a single edge. -/
theorem production_path_in_transitive_order
    (transitive : ∀ a b c, w.produces a b → w.produces b c → w.produces a c) (a b : α) :
    ProductionPath w a b ↔ a = b ∨ w.produces a b := by
  constructor
  · intro path
    induction path with
    | same => exact Or.inl rfl
    | step edge _ ih =>
      rcases ih with rfl | later
      · exact Or.inr edge
      · exact Or.inr (transitive _ _ _ edge later)
  · rintro (rfl | edge)
    · exact .same _
    · exact .step edge (.same _)

/-- A sufficient order-unity premise for XXIX.2. Any two actual beings in
    the natural order have a common causal ancestor (possibly one of the two).
    This is an additional premise beyond the XXIX.1 collection argument. -/
def CommonAncestry (w : World α) : Prop :=
  ∀ x y, w.existsHere x → w.existsHere y → ∃ a, ProductionPath w a x ∧ ProductionPath w a y

/-- Common ancestry with an actual source puts every actual vertex downstream from it. -/
theorem source_reaches_of_common (common : CommonAncestry w) {g : α}
    (actual : w.existsHere g) (root : Unproduced w g) {x : α} (hx : w.existsHere x) :
    ProductionPath w g x := by
  obtain ⟨a, ag, ax⟩ := common g x actual hx
  exact path_to_unproduced ag root ▸ ax

/-- In a pointed order the collection predicate can be interpreted by the
    existence of an entering edge. No collection premise is required. -/
def collection_of_common_source (actualProducer : ∀ c x, w.produces c x → w.existsHere c)
    (common : CommonAncestry w) {g : α} (actual : w.existsHere g) (root : Unproduced w g) :
    TotalityLaws w where
  dependentCollection S := ∃ c x, ¬ S c ∧ S x ∧ w.produces c x
  actualProducer := actualProducer
  fromMembers S nonempty present produced := by
    obtain ⟨x, hx⟩ := nonempty
    exact path_enters_collection (source_reaches_of_common common actual root (present x hx))
      (fun hg => root (produced g hg)) hx
  externalSource _ h := h

/-- XXIX.2. A producer-closed observable domain inherits the ambient
    collection principle, including the requirement that the witness lie in it. -/
theorem collection_in_closed_domain (laws : TotalityLaws w) {D S : α → Prop}
    (closed : ∀ c x, D x → w.produces c x → D c)
    (sub : ∀ x, S x → D x) (nonempty : ∃ x, S x)
    (actual : ∀ x, S x → w.existsHere x) (produced : ∀ x, S x → ∃ c, D c ∧ w.produces c x) :
    ∃ c x, D c ∧ ¬ S c ∧ S x ∧ w.produces c x := by
  have dependent := laws.fromMembers S nonempty actual (fun x h => by
    obtain ⟨c, _, edge⟩ := produced x h
    exact ⟨c, edge⟩)
  obtain ⟨c, x, outside, inside, edge⟩ := laws.externalSource S dependent
  exact ⟨c, x, closed c x (sub x inside) edge, outside, inside, edge⟩

/-- For paths beginning at a source it suffices to close direct edges from
    that source under one more step. Other edges need not compose. -/
theorem path_iff_direct_from {r : α}
    (extend : ∀ x y, w.produces r x → w.produces x y → w.produces r y) (x : α) :
    ProductionPath w r x ↔ r = x ∨ w.produces r x := by
  have follow {a b : α} (p : ProductionPath w a b) :
      r = a ∨ w.produces r a → r = b ∨ w.produces r b := by
    induction p with
    | same => exact id
    | step edge _ ih =>
      rintro (rfl | head)
      · exact ih (Or.inr edge)
      · exact ih (Or.inr (extend _ _ head edge))
  constructor
  · intro p
    exact follow p (Or.inl rfl)
  · rintro (rfl | edge)
    · exact .same _
    · exact .step edge (.same _)

theorem one_source_in_order (laws : TotalityLaws w) (unified : CommonAncestry w)
    (inhabited : ∃ e, w.existsHere e) :
    ∃ g, w.existsHere g ∧ Unproduced w g ∧
      (∀ x, w.existsHere x → ProductionPath w g x) ∧
      (∀ x, w.existsHere x → (Unproduced w x ↔ x = g)) := by
  obtain ⟨e, he⟩ := inhabited
  obtain ⟨g, actual, first, _⟩ := first_source_for laws he
  have reaches (x : α) (hx : w.existsHere x) : ProductionPath w g x := by
    obtain ⟨a, ag, ax⟩ := unified g x actual hx
    exact path_to_unproduced ag first ▸ ax
  let strict := fun a x => ∃ y, ProductionPath w a y ∧ w.produces y x
  have noStrict (x : α) : Unproduced w x ↔ ¬ ∃ a, strict a x := by
    constructor
    · rintro h ⟨_, y, _, edge⟩
      exact h ⟨y, edge⟩
    · rintro noPath ⟨a, edge⟩
      exact noPath ⟨a, a, .same a, edge⟩
  have unique := DMXXIX.one_source_of_the_ordered_universe strict w.existsHere
    (fun x => w.existsHere x ∧ x ≠ g) g ((noStrict g).1 first)
    (fun _ hx ne => ⟨hx, ne⟩) (fun x hx => (path_last (reaches x hx.1)).resolve_left (Ne.symm hx.2))
  exact ⟨g, actual, first, reaches, fun x hx => (noStrict x).trans (unique x hx)⟩

/-- Under the collection premises every actual item has an unproduced ancestor.
    Common ancestry is then exactly the extra condition needed for uniqueness. -/
theorem common_ancestry_iff_unique_source (laws : TotalityLaws w) (inhabited : ∃ x, w.existsHere x) :
    CommonAncestry w ↔ ∃! g, w.existsHere g ∧ Unproduced w g := by
  constructor
  · intro common
    obtain ⟨g, actual, first, _, characterizes⟩ := one_source_in_order laws common inhabited
    exact ⟨g, ⟨actual, first⟩, fun x hx => (characterizes x hx.1).mp hx.2⟩
  · rintro ⟨g, _, unique⟩
    have reaches (x : α) (actual : w.existsHere x) : ProductionPath w g x := by
      obtain ⟨r, present, first, path⟩ := first_source_for laws actual
      exact unique r ⟨present, first⟩ ▸ path
    exact fun x y hx hy => ⟨g, reaches x hx, reaches y hy⟩

open Topic

def sampleCommunication : Communication sample where
  principle := sample.properCause
  givesBeing := fun x y => sample.dependsOn y x
  characterizes x y := by cases x <;> cases y <;> simp [World.properCause, sample]
  reception _ _ := Iff.rfl
  origin x y := by cases x <;> cases y <;> simp [World.properCause, sample]

inductive SampleAction where
  | firstTree | firstFruit | firstSize | treeFruit

def sampleActions : Actions sample SampleAction where
  source
    | .treeFruit => tree
    | _ => god
  effect
    | .firstTree => tree
    | .firstFruit | .treeFruit => fruit
    | .firstSize => quantity
  occurs _ := True
  realizes x e := by
    constructor
    · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨.firstTree, trivial, rfl, rfl⟩
      · exact ⟨.firstFruit, trivial, rfl, rfl⟩
      · exact ⟨.firstSize, trivial, rfl, rfl⟩
      · exact ⟨.treeFruit, trivial, rfl, rfl⟩
    · rintro ⟨a, _, rfl, rfl⟩
      cases a <;> simp [sample]

private theorem sample_first_unproduced : Unproduced sample god := by
  simp [Unproduced, sample]

private theorem sample_first_produces {x : Topic} (hx : sample.existsHere x) (other : x ≠ god) :
    sample.produces god x := by
  cases x <;> simp_all [sample]

/-- A dependent collection in this interpretation is nonempty, consists of
    actuals, and omits the first source. Every such collection receives an
    efficient contribution from outside itself. -/
def sampleTotalityLaws : TotalityLaws sample where
  dependentCollection S := (∃ x, S x) ∧ (∀ x, S x → sample.existsHere x) ∧ ¬ S god
  actualProducer x e := by cases x <;> simp [sample]
  fromMembers S nonempty actual each := by
    exact ⟨nonempty, actual, fun member => sample_first_unproduced (each god member)⟩
  externalSource S h := by
    obtain ⟨⟨x, hx⟩, actual, outside⟩ := h
    have other : x ≠ god := fun eq => outside (eq ▸ hx)
    exact ⟨god, x, outside, hx, sample_first_produces (actual x hx) other⟩

theorem sample_common_ancestry : CommonAncestry sample := by
  have fromFirst (x : Topic) (actual : sample.existsHere x) : ProductionPath sample god x := by
    by_cases same : x = god
    · cases same
      exact .same _
    · exact .step (sample_first_produces actual same) (.same _)
  exact fun x y hx hy => ⟨god, fromFirst x hx, fromFirst y hy⟩

theorem sample_first_source_and_intermediate :
    Unproduced sample god ∧ (∀ x, sample.existsHere x → ProductionPath sample god x) ∧
    Intermediate sample tree ∧ sample.produces tree fruit ∧ sample.dependsOn fruit tree := by
  obtain ⟨g, _, _, reaches, unique⟩ := one_source_in_order sampleTotalityLaws sample_common_ancestry
    ⟨god, by simp [sample]⟩
  have eq : god = g := (unique god (by simp [sample])).1 sample_first_unproduced
  have ⟨produces, _, depends⟩ :=
    producer_and_received_being sampleActions sampleCommunication (act := .treeFruit) trivial
  exact ⟨sample_first_unproduced, eq ▸ reaches, ⟨⟨god, by simp [sample]⟩, ⟨fruit, produces⟩⟩,
    produces, depends⟩

/-- A counterinterpretation of the causal premises alone. The four actuals
    form two producing pairs. Other field meanings are inherited from sample. -/
def separateOrders : World Topic :=
  { sample with
    efficient := fun x e => (x = god ∧ e = fruit) ∨ (x = tree ∧ e = quantity)
    dependsOn := fun e x => (x = god ∧ e = fruit) ∨ (x = tree ∧ e = quantity) }

private theorem separate_roots :
    Unproduced separateOrders god ∧ Unproduced separateOrders tree := by
  simp [Unproduced, separateOrders]

def separateTotalityLaws : TotalityLaws separateOrders where
  dependentCollection S :=
    (∃ x, S x) ∧ (∀ x, S x → separateOrders.existsHere x) ∧ ¬ S god ∧ ¬ S tree
  actualProducer x e := by cases x <;> simp [separateOrders, sample]
  fromMembers S nonempty actual each :=
    ⟨nonempty, actual, fun h => separate_roots.1 (each god h),
      fun h => separate_roots.2 (each tree h)⟩
  externalSource S h := by
    obtain ⟨⟨x, hx⟩, actual, noGod, noTree⟩ := h
    have ax := actual x hx
    rcases ax with rfl | rfl | rfl | rfl
    · exact (noGod hx).elim
    · exact (noTree hx).elim
    · exact ⟨god, fruit, noGod, hx, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨tree, quantity, noTree, hx, Or.inr ⟨rfl, rfl⟩⟩

private theorem path_preserves_component {x y : Topic} (p : ProductionPath separateOrders x y) :
    (x = god ∨ x = fruit) ↔ (y = god ∨ y = fruit) := by
  induction p with
  | same => exact Iff.rfl
  | step edge _ ih =>
    apply Iff.trans _ ih
    rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Both orders satisfy the same XXIX.1 totality laws. Each unproduced root
    actually produces, and induction over production paths keeps the two
    components disjoint. XXIX.2 therefore needs a premise about unity. -/
theorem separate_orders_counterexample :
    Unproduced separateOrders god ∧ Unproduced separateOrders tree ∧
    separateOrders.produces god fruit ∧ separateOrders.produces tree quantity ∧
    ¬ ProductionPath separateOrders god quantity ∧ ¬ ProductionPath separateOrders tree fruit ∧
    ¬ CommonAncestry separateOrders ∧
    ¬ ∃ g, ∀ x, separateOrders.existsHere x → (Unproduced separateOrders x ↔ x = g) := by
  have distinct : god ≠ tree := by decide
  have actualGod : separateOrders.existsHere god := by simp [separateOrders, sample]
  have actualTree : separateOrders.existsHere tree := by simp [separateOrders, sample]
  refine ⟨separate_roots.1, separate_roots.2, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · intro p
    simpa using (path_preserves_component p).1 (Or.inl rfl)
  · intro p
    simpa using (path_preserves_component p).2 (Or.inr rfl)
  · intro unified
    obtain ⟨a, ag, atree⟩ := unified god tree actualGod actualTree
    exact distinct ((path_to_unproduced ag separate_roots.1).symm.trans
      (path_to_unproduced atree separate_roots.2))
  · rintro ⟨g, unique⟩
    exact distinct (((unique god actualGod).1 separate_roots.1).trans
      ((unique tree actualTree).1 separate_roots.2).symm)

end Suarez.Integrated
