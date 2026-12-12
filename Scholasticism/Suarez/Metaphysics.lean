import Scholasticism.Suarez.ScopeExample
import Scholasticism.Suarez.Foundations01
import Scholasticism.Suarez.Foundations02
import Scholasticism.Suarez.Foundations03
import Scholasticism.Suarez.Foundations04
import Scholasticism.Suarez.Foundations05
import Scholasticism.Suarez.Foundations06
import Scholasticism.Suarez.Foundations07
import Scholasticism.Suarez.Foundations08
import Scholasticism.Suarez.Foundations09
import Scholasticism.Suarez.Foundations10
import Scholasticism.Suarez.Foundations11
import Scholasticism.Suarez.CausesXII
import Scholasticism.Suarez.CausesXIII
import Scholasticism.Suarez.CausesXIV
import Scholasticism.Suarez.CausesXV
import Scholasticism.Suarez.CausesXVI
import Scholasticism.Suarez.CausesXVII
import Scholasticism.Suarez.CausesXVIII
import Scholasticism.Suarez.CausesXIX
import Scholasticism.Suarez.CausesXX
import Scholasticism.Suarez.CausesXXI
import Scholasticism.Suarez.CausesXXII
import Scholasticism.Suarez.CausesXXIII
import Scholasticism.Suarez.CausesXXIV
import Scholasticism.Suarez.CausesXXV
import Scholasticism.Suarez.CausesXXVI
import Scholasticism.Suarez.CausesXXVII
import Scholasticism.Suarez.Substances28
import Scholasticism.Suarez.Substances29
import Scholasticism.Suarez.Substances30
import Scholasticism.Suarez.Substances31
import Scholasticism.Suarez.Substances32
import Scholasticism.Suarez.Substances33
import Scholasticism.Suarez.Substances34
import Scholasticism.Suarez.Substances35
import Scholasticism.Suarez.Substances36
import Scholasticism.Suarez.Substances37
import Scholasticism.Suarez.Substances38
import Scholasticism.Suarez.Substances39
import Scholasticism.Suarez.AccidentsXL
import Scholasticism.Suarez.AccidentsXLI
import Scholasticism.Suarez.AccidentsXLII
import Scholasticism.Suarez.AccidentsXLIII
import Scholasticism.Suarez.AccidentsXLIV
import Scholasticism.Suarez.AccidentsXLV
import Scholasticism.Suarez.AccidentsXLVI
import Scholasticism.Suarez.AccidentsXLVII
import Scholasticism.Suarez.AccidentsXLVIII
import Scholasticism.Suarez.AccidentsXLIX
import Scholasticism.Suarez.AccidentsL
import Scholasticism.Suarez.AccidentsLI
import Scholasticism.Suarez.AccidentsLII
import Scholasticism.Suarez.AccidentsLIII
import Scholasticism.Suarez.AccidentsLIV
import Scholasticism.Suarez.SectionRefinements
import Scholasticism.Suarez.Constitution
import Scholasticism.Suarez.PossibleEssence
import Scholasticism.Suarez.IntegratedCircumstances
import Scholasticism.Suarez.IntegratedPredication
import Scholasticism.Suarez.IntegratedNaturalModel
import Scholasticism.Suarez.IntegratedAgency
import Scholasticism.Suarez.IntegratedCategories
import Scholasticism.Suarez.IntegratedCreation
import Scholasticism.Suarez.IntegratedIntellect
import Scholasticism.Suarez.IntegratedSubstanceOrder
import Scholasticism.Suarez.FirstSourceAndRegress
import Scholasticism.Suarez.WorldExtension
import Scholasticism.Suarez.WorldBasisModels

namespace Suarez.Integrated

/-- Three ways a direct topic is included in the joint account of being. -/
inductive Origin where | first | produced | potential deriving DecidableEq

def hasOrigin {α : Type u} (w : World α) (x : α) : Origin → Prop
  | .first => x = w.god
  | .produced => ∃ c, w.produces c x
  | .potential => w.merelyPossible x

variable {α : Type u} {Act : Type v} {w : World α} {a : Attributes α}

private theorem unique_origin_cases (p : Origin → Prop) :
    (∃! k, p k) ↔
      (p .first ∧ ¬ p .produced ∧ ¬ p .potential) ∨
      (p .produced ∧ ¬ p .first ∧ ¬ p .potential) ∨
      (p .potential ∧ ¬ p .first ∧ ¬ p .produced) := by
  classical
  have ex (q : Origin → Prop) : (∃ k, q k) ↔ q .first ∨ q .produced ∨ q .potential := by
    constructor
    · rintro ⟨k,h⟩
      cases k <;> simp_all
    · rintro (h | h | h)
      exacts [⟨.first,h⟩, ⟨.produced,h⟩, ⟨.potential,h⟩]
  have all (q : Origin → Prop) : (∀ k, q k) ↔ q .first ∧ q .produced ∧ q .potential := by
    constructor
    · exact fun h => ⟨h _, h _, h _⟩
    · rintro ⟨f,d,t⟩ k
      cases k <;> assumption
  simp only [ExistsUnique, ex, all]
  simp

/-- With scope fixed by I.1 and actual products fixed by XII, the named partition holds
    precisely when the designated subject is actual, lacks a producer, and every other actual
    subject has a producer. The equivalence quantifies over worlds without a common-ancestry law. -/
theorem named_origin_partition_iff
    (scope : Adequate w.inScope w.canExist)
    (actualReal : ∀ x, w.existsHere x → w.canExist x)
    (productActual : ∀ c x, w.produces c x → w.existsHere x) :
    (∀ x, w.inScope x ↔ ∃! k, hasOrigin w x k) ↔
      w.existsHere w.god ∧ (¬ ∃ c, w.produces c w.god) ∧
      ∀ x, w.existsHere x → x ≠ w.god → ∃ c, w.produces c x := by
  classical
  simp only [unique_origin_cases, hasOrigin, World.merelyPossible, World.potentialOnly]
  constructor
  · intro h
    have atGod := h w.god
    have scopeGod := scope w.god
    have ifProduced (p : ∃ c, w.produces c w.god) : w.existsHere w.god :=
      p.elim (fun c e => productActual c _ e)
    have actual : w.existsHere w.god := by
      by_contra absent
      have noEdge : ¬ ∃ c, w.produces c w.god := fun e => absent (ifProduced e)
      rw [← scopeGod] at atGod
      by_cases possible : w.canExist w.god <;> simp [absent, possible, noEdge] at atGod
    have direct := (scope w.god).mp (actualReal _ actual)
    have unique := atGod.mp direct
    refine ⟨actual, ?_, ?_⟩
    · simpa [actual] using unique
    · intro x hx other
      have cases := (h x).mp ((scope x).mp (actualReal x hx))
      simpa [other, hx] using cases
  · rintro ⟨hg, noProducer, others⟩ x
    rw [← scope x]
    by_cases first : x = w.god
    · subst x
      simp [hg, noProducer, actualReal _ hg]
    · by_cases actual : w.existsHere x
      · simp [first, actual, actualReal x actual, others x actual first]
      · have absent : ¬ ∃ c, w.produces c x := fun ⟨c, e⟩ => actual (productActual c _ e)
        simp [first, actual, absent]

theorem direct_iff_unique_origin (s : System w a Act) (x : α) :
    w.inScope x ↔ ∃! k, hasOrigin w x k :=
  (named_origin_partition_iff (real_being_adequate_of_tests s.scope s.catalogue) s.actualReal
    (fun c y e => (s.production c y e).1)).mpr
      ⟨s.firstActual, fun ⟨c,e⟩ => s.firstUnproducible (s.production c _ e).2,
        s.being.actual_creature_has_cause⟩ x

/-- II.2. Suppose that members of each of the three classes agree in some one respect. A further
    premise about abstraction allows a thinker to form a concept that applies to every member. -/
theorem common_object_across_origins {β : Type z} (s : System w a Act) (beingAspect : β)
    (agreesIn fallsUnder : α → β → Prop)
    (casesAgree : ∀ k x, hasOrigin w x k → agreesIn x beingAspect)
    (abstracts : ∀ b, (∀ x, w.canExist x → agreesIn x b) → ∀ x, w.canExist x → fallsUnder x b) :
    ∃ b, ∀ x, w.inScope x → fallsUnder x b := by
  have scope : Adequate w.inScope w.canExist := real_being_adequate_of_tests s.scope s.catalogue
  have agree (x) (real : w.canExist x) : agreesIn x beingAspect := by
    obtain ⟨k, hx, _⟩ := (direct_iff_unique_origin s x).mp ((scope x).mp real)
    exact casesAgree k x hx
  obtain ⟨b, under⟩ := unity_of_objective_concept beingAspect w.canExist agreesIn fallsUnder agree abstracts
  exact ⟨b, fun x direct => under x ((scope x).mpr direct)⟩

/-- In one admitted circumstance the second tree is merely possible. In the other it is produced and
    has a feature fitting for a tree. Both circumstances satisfy the common premises and put the
    tree in scope. -/
theorem possible_tree_across_realizations :
    (∃! k, hasOrigin sample .possibleTree k) ∧ hasOrigin sample .possibleTree .potential ∧
    hasOrigin withSecondTree .possibleTree .produced ∧
    withSecondTree.inScope .possibleTree ∧ hasFittingFeature (illustration withSecondTree) .possibleTree ∧
    ¬ hasFittingFeature (illustration sample) .possibleTree := by
  have ⟨direct, possible, _⟩ := possible_tree_before_production
  have actual : withSecondTree.existsHere .possibleTree := Or.inr rfl
  have produced : hasOrigin withSecondTree .possibleTree .produced :=
    ⟨.god, Or.inr ⟨rfl, rfl⟩⟩
  have second := Situation.system .secondTree
  have good := (actual_attributes second.attributes .possibleTree).2.2.mpr actual
  exact ⟨(direct_iff_unique_origin sampleSystem _).mp direct, possible, produced,
    direct, good, ((sample_possible_goodness _).mp possible).2⟩

/-- I.1, II.4 and XXIX. The first case is characterized solely by actual
    existence and the absence of a producer. Each case concerns one stage. -/
def fitsStatus (w : World α) (x : α) : Origin → Prop
  | .first => w.existsHere x ∧ ¬ ∃ source, w.produces source x
  | .produced => ∃ source, w.produces source x
  | .potential => w.merelyPossible x

theorem fitsStatus_iff_hasOrigin (s : System w a Act) (x : α) (k : Origin) :
    fitsStatus w x k ↔ hasOrigin w x k := by
  cases k with
  | first =>
    constructor
    · rintro ⟨actual, unproduced⟩
      exact ((source_identification s).2 x actual).mp unproduced
    · rintro rfl
      exact ⟨s.firstActual, fun ⟨c, edge⟩ => s.firstUnproducible (s.production c _ edge).2⟩
  | produced => rfl
  | potential => rfl

/-- When the first status means any actual unproduced subject, the entire partition is
    equivalent to actuality of products, given the scope theorem and actuality's modal inclusion. -/
theorem unnamed_status_partition_iff (scope : Adequate w.inScope w.canExist)
    (actualReal : ∀ x, w.existsHere x → w.canExist x) :
    (∀ x, w.inScope x ↔ ∃! k, fitsStatus w x k) ↔
    (∀ c x, w.produces c x → w.existsHere x) := by
  classical
  simp only [unique_origin_cases, fitsStatus, World.merelyPossible, World.potentialOnly]
  constructor
  · intro h c x e
    have made : ∃ a, w.produces a x := ⟨c,e⟩
    have classified := h x
    have scopeHere := scope x
    by_contra absent
    rw [← scopeHere] at classified
    by_cases possible : w.canExist x <;> simp [absent, possible, made] at classified
  · intro target x
    rw [← scope x]
    by_cases actual : w.existsHere x
    · have possible := actualReal x actual
      by_cases made : ∃ c, w.produces c x <;> simp [actual, possible, made]
    · have absent : ¬ ∃ c, w.produces c x := fun ⟨c,e⟩ => actual (target c _ e)
      simp [actual, absent]

theorem scope_iff_unique_status (s : System w a Act) (x : α) :
    w.inScope x ↔ ∃! k, fitsStatus w x k :=
  (unnamed_status_partition_iff (real_being_adequate_of_tests s.scope s.catalogue) s.actualReal).mpr
    (fun c y e => (s.production c y e).1) x

/-- I.1, II.4 and LIV.1. Suppose a thinker represents x as an entity although
    x does not actually exist. Its capacity for existence decides whether it
    belongs to the subject matter of metaphysics. -/
theorem status_of_nonactual_object_of_thought (s : System w a Act) {x : α}
    (represented : s.presented x) (nonactual : ¬ w.existsHere x) :
    (w.inScope x ↔ w.merelyPossible x) ∧ (w.isThoughtConstruct x ↔ ¬ w.canExist x) := by
  have scope := real_being_adequate_of_tests s.scope s.catalogue x
  exact ⟨⟨fun h => ⟨scope.mpr h, nonactual⟩, fun h => scope.mp h.1⟩,
    ⟨fun h => ((s.intentional x).mp h).2, fun h => (s.intentional x).mpr ⟨represented, h⟩⟩⟩

/-- XII.2–3. The order of the arguments changes with the direction of explanation.
    The same source can occupy more than one role. -/
theorem dependence_iff_four_roles (laws : Communication w) (item source : α) :
    w.dependsOn item source ↔
      (w.materiallySupports source item ∨ w.givesFormTo source item) ∨
      w.produces source item ∨ w.isEndFor source item :=
  (proper_cause_iff_received_dependence laws source item).symm

/-- A counterexample to identifying the bearer of a particular feature with
    its producer. The property instance is the size of this tree at this stage. -/
theorem bearer_can_differ_from_producer :
    ∃ feature bearer producer, sample.isBorneBy feature bearer ∧ sample.dependsOn feature bearer ∧
      sample.produces producer feature ∧ ¬ sample.produces bearer feature ∧ producer ≠ bearer := by
  have borne : sample.isBorneBy .quantity .tree := ⟨rfl, rfl⟩
  obtain ⟨_, _, depends, _⟩ := origin_of_inhering_accident sampleSystem borne
  obtain ⟨_, other, k, producer, occurs, source, effect, _⟩ := sample_has_distinct_sources_of_quantity
  have produces := (sampleSystem.actions.realizes producer .quantity).mpr ⟨k, occurs, source, effect⟩
  exact ⟨.quantity, .tree, producer, borne, depends, produces, other, fun eq => other (eq ▸ produces)⟩

end Suarez.Integrated
