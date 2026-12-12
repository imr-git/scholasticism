import Scholasticism.Suarez.IntegratedAccidents
import Scholasticism.Suarez.IntegratedAttributes
import Scholasticism.Suarez.IntegratedBeing
import Scholasticism.Suarez.IntegratedCauses
import Scholasticism.Suarez.IntegratedChange

namespace Suarez.Integrated

variable {α : Type u} {Act : Type v} {w : World α} {a : Attributes α}

/-- XXII.3 allows several agents to participate in a single act of production. Pairing that act with a
    particular producer recovers the source-specific account in XVII. -/
structure Exercises (w : World α) (Act : Type v) where
  proceedsFrom : Act → α → Prop
  effect : Act → α
  occurs : Act → Prop
  realizes : ∀ c x, w.produces c x ↔ ∃ k, occurs k ∧ proceedsFrom k c ∧ effect k = x

def Exercises.atSource (e : Exercises w Act) : Actions w (Act × α) where
  source := Prod.snd
  effect k := e.effect k.1
  occurs k := e.occurs k.1 ∧ e.proceedsFrom k.1 k.2
  realizes c x := by
    constructor
    · intro edge
      obtain ⟨k, h, origin, dst⟩ := (e.realizes c x).mp edge
      exact ⟨(k, c), ⟨h, origin⟩, rfl, dst⟩
    · rintro ⟨⟨k, c⟩, ⟨h, origin⟩, rfl, dst⟩
      exact (e.realizes c x).mpr ⟨k, h, origin, dst⟩

theorem exercised_dependence (e : Exercises w Act) (comm : Communication w)
    {k : Act} {c : α} (occurs : e.occurs k) (fromSource : e.proceedsFrom k c) :
    w.dependsOn (e.effect k) c :=
  (producer_and_received_being e.atSource comm (act := (k, c)) ⟨occurs, fromSource⟩).2.2

/-- These premises constrain a single domain of topics, acts of production, and the features of each
    topic. They imply that anything capable of existence is in scope, every actual created thing
    has a producer, and each particular feature with a bearer depends on that bearer. -/
structure System (w : World α) (a : Attributes α) (Act : Type v) where
  communication : Communication w
  actions : Exercises w Act
  actualProducer : ∀ c x, w.produces c x → w.existsHere c
  common : CommonAncestry w
  attributes : AttributeLaws w a
  scope : ScopeTests w.subject
  catalogue : ∃ p, Adequate w.inScope (w.subject.covers p)
  actualReal : ∀ x, w.existsHere x → w.canExist x
  aptitudeReal : ∀ x, w.producible x → w.canExist x
  intelligibility : ∀ x, w.producible x → w.conceivedAsPossible x
  firstActual : w.existsHere w.god
  firstUnproducible : ¬ w.producible w.god
  production : ∀ c x, w.produces c x → w.existsHere x ∧ w.producible x
  presented : α → Prop
  aptitude : α → α → Prop
  intentional : ∀ x, w.isThoughtConstruct x ↔ presented x ∧ ¬ w.canExist x
  reception : ∀ f s, w.isBorneBy f s → w.existsHere f ∧ w.existsHere s ∧ ¬ w.substance f ∧ aptitude f s
  support : ∀ f s, w.isBorneBy f s → w.materiallySupports s f

/-- The full system supplies the collection principle used in the earlier unnamed-source argument. -/
def System.totality (s : System w a Act) : TotalityLaws w :=
  collection_of_common_source s.actualProducer s.common s.firstActual
    (fun ⟨c, edge⟩ => s.firstUnproducible (s.production c _ edge).2)

/-- The causal argument first yields an unnamed source. The premises that God exists and cannot be
    produced identify God as that source. Uniqueness is relative to an order with common ancestry. -/
theorem source_identification (s : System w a Act) :
    (∀ x, w.existsHere x → ProductionPath w w.god x) ∧
    (∀ x, w.existsHere x → (Unproduced w x ↔ x = w.god)) := by
  obtain ⟨g, _, _, reaches, unique⟩ := one_source_in_order s.totality s.common ⟨_, s.firstActual⟩
  have independent : Unproduced w w.god := fun ⟨c, h⟩ => s.firstUnproducible (s.production c _ h).2
  have eq := (unique _ s.firstActual).mp independent
  cases eq
  exact ⟨reaches, unique⟩

def System.being (s : System w a Act) : BeingLaws w where
  scope := s.scope
  catalogue := s.catalogue
  actual_real := s.actualReal
  producible_real := s.aptitudeReal
  intelligible_as_possible := s.intelligibility
  reason_only x h := ((s.intentional x).mp h).2
  source_actual := s.firstActual
  source_unproducible := s.firstUnproducible
  actual_creature_has_cause x hx other := by
    apply Classical.byContradiction
    exact fun h => other (((source_identification s).2 x hx).mp h)
  production := s.production

def System.accidents (s : System w a Act) : AccidentLaws w s.aptitude s.presented where
  actual_real := s.actualReal
  scope := real_being_adequate_of_tests s.scope s.catalogue
  intentional := s.intentional
  reception := s.reception
  support := s.support
  material_dependence f b h := (proper_cause_iff_received_dependence s.communication b f).mp
    (Or.inl (Or.inl h))

/-- I.1 and II.4 determine the extension of the subject matter. XXVIII–XXIX and XXXI classify its
    members by existence and production. For a produced item, XVII supplies a productive act, XII
    yields dependence, and X supplies a feature fitting to the item. -/
theorem direct_scope_by_origin (s : System w a Act) (x : α) :
    w.inScope x ↔ x = w.god ∨
      (∃ k c, s.actions.occurs k ∧ s.actions.proceedsFrom k c ∧ s.actions.effect k = x ∧ w.dependsOn x c ∧
        hasFittingFeature a x) ∨ w.merelyPossible x := by
  have scope : Adequate w.inScope w.canExist := real_being_adequate_of_tests s.scope s.catalogue
  have division := nominal_being_by_origin_or_potential s.being x
  rw [← scope x, division]
  constructor
  · rintro (first | ⟨c, edge⟩ | possible)
    · exact Or.inl first
    · obtain ⟨k, occurs, origin, effect⟩ := (s.actions.realizes c x).mp edge
      have reception := exercised_dependence s.actions s.communication occurs origin
      have good := (actual_attributes s.attributes x).2.2.mpr (s.production c x edge).1
      exact Or.inr (Or.inl ⟨k, c, occurs, origin, effect, effect ▸ reception, good⟩)
    · exact Or.inr (Or.inr possible)
  · rintro (first | ⟨k, c, occurs, origin, effect, _, _⟩ | possible)
    · exact Or.inl first
    · exact Or.inr (Or.inl ⟨_, (s.actions.realizes c x).mpr ⟨k, occurs, origin, effect⟩⟩)
    · exact Or.inr (Or.inr possible)

/-- If a particular feature belongs to a bearer, that bearer sustains it. The causal argument also
    gives a producer of the feature. The two witnesses can differ. -/
theorem origin_of_inhering_accident (s : System w a Act) {f b : α} (h : w.isBorneBy f b) :
    w.inScope f ∧ w.materiallySupports b f ∧ w.dependsOn f b ∧
    ∃ k c, s.actions.occurs k ∧ s.actions.proceedsFrom k c ∧ s.actions.effect k = f ∧ w.dependsOn f c := by
  have received := inhering_accident_and_subject s.accidents h
  have actual := (s.reception f b h).1
  have other : f ≠ w.god := fun eq => received.2.1 (eq ▸ s.scope.god_substance)
  obtain ⟨producer, edge⟩ := s.being.actual_creature_has_cause f actual other
  obtain ⟨k, occurs, origin, effect⟩ := (s.actions.realizes producer f).mp edge
  have dependence := exercised_dependence s.actions s.communication occurs origin
  exact ⟨received.1, s.support f b h, s.accidents.material_dependence _ _ (s.support f b h),
    k, producer, occurs, origin, effect, effect ▸ dependence⟩

def sampleExercises : Exercises sample Change.Exercise where
  proceedsFrom := Change.proceedsFrom
  effect := Change.term
  occurs k := Change.occurs k 0
  realizes c x := by simpa only [Change.at_generation_is_sample] using Change.efficient_iff_exercised 0 c x

def sampleSystem : System sample (illustration sample) Change.Exercise where
  communication := sampleCommunication
  actions := sampleExercises
  actualProducer := sampleTotalityLaws.actualProducer
  common := sample_common_ancestry
  attributes := circumstance_attribute_laws false
  scope := sample_being_laws.scope
  catalogue := sample_being_laws.catalogue
  actualReal := sample_being_laws.actual_real
  aptitudeReal := sample_being_laws.producible_real
  intelligibility := sample_being_laws.intelligible_as_possible
  firstActual := sample_being_laws.source_actual
  firstUnproducible := sample_being_laws.source_unproducible
  production := sample_being_laws.production
  presented := presentedAsBeing
  aptitude := sizeAptitude
  intentional := sample_accident_laws.intentional
  reception := sample_accident_laws.reception
  support := sample_accident_laws.support

theorem sample_has_distinct_sources_of_quantity :
    sample.materiallySupports .tree .quantity ∧ ¬ sample.produces .tree .quantity ∧
    ∃ k c, sampleSystem.actions.occurs k ∧ sampleSystem.actions.proceedsFrom k c ∧
      sampleSystem.actions.effect k = .quantity ∧ sample.dependsOn .quantity c :=
  let h := origin_of_inhering_accident sampleSystem (f := .quantity) (b := .tree) ⟨rfl, rfl⟩
  ⟨h.2.1, by simp [sample], h.2.2.2⟩

/-- One production of the fruit establishes two dependence edges.
    The tree itself lies downstream from the first source. -/
theorem concurrence_in_one_order :
    ∃ k, sampleSystem.actions.occurs k ∧ sampleSystem.actions.effect k = .fruit ∧
      sampleSystem.actions.proceedsFrom k .god ∧ sampleSystem.actions.proceedsFrom k .tree ∧
      sample.dependsOn .fruit .god ∧ sample.dependsOn .fruit .tree ∧ ProductionPath sample .god .tree := by
  obtain ⟨k, _, active, _, _, divine⟩ := Change.fruit_generation_witness
  obtain ⟨occurs, tree, fruit⟩ := active
  have firstDep := exercised_dependence sampleExercises sampleCommunication (k := k) occurs divine
  have treeDep := exercised_dependence sampleExercises sampleCommunication (k := k) occurs tree
  exact ⟨k, occurs, fruit, divine, tree, fruit ▸ firstDep, fruit ▸ treeDep,
    (source_identification sampleSystem).1 _ (by simp [sample])⟩

end Suarez.Integrated
