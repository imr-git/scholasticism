import Scholasticism.Suarez.IntegratedSystem
import Scholasticism.Suarez.Foundations03
import Scholasticism.Suarez.Foundations05
import Scholasticism.Suarez.Foundations06
import Scholasticism.Suarez.Foundations07
import Scholasticism.Suarez.Foundations09
import Scholasticism.Suarez.Foundations11

namespace Suarez.Integrated

variable {α : Type u} {κ : Type v}

/-- Nature as predicable is a different sort from its individual bearers. -/
inductive Description (α : Type u) (κ : Type v) where
  | individual (x : α)
  | specific (k : κ)

def exemplifies (w : World α) (ofKind : α → κ → Prop) :
    Description α κ → α → Prop
  | .individual y, x => w.existsHere x ∧ x = y
  | .specific k, x => w.existsHere x ∧ ofKind x k

/-- V.1, VI.5. A pair of actual individuals of one species grounds a common
    predication. Neither immediately exists as the other individual. -/
theorem common_predication {w : World α} (ofKind : α → κ → Prop) {x y : α} {k : κ}
    (ax : w.existsHere x) (ay : w.existsHere y) (different : x ≠ y) (kx : ofKind x k) (ky : ofKind y k) :
    (∃ d, exemplifies w ofKind d x ∧ exemplifies w ofKind d y) ∧
    ¬ (∃ z, exemplifies w ofKind (.individual z) x ∧ exemplifies w ofKind (.individual z) y) := by
  let sameKind := fun p q => w.existsHere p ∧ w.existsHere q ∧ ofKind p k ∧ ofKind q k
  have common := universal_from_real_similarity x y (Description.specific k) sameKind
    (fun p d => exemplifies w ofKind d p) (exemplifies w ofKind) ⟨ax, ay, kx, ky⟩
    (fun h => ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2⟩⟩) (fun _ _ h => h)
  let realized := fun z t => exemplifies w ofKind (.individual z) t
  have individual := immediate_existence_is_individual w.existsHere realized
    (fun z h => ⟨z, h, rfl⟩) (fun _ _ _ h j => h.2.trans j.2.symm)
  refine ⟨common, ?_⟩
  rintro ⟨z, hz, jz⟩
  have present : w.existsHere z := hz.2 ▸ ax
  obtain ⟨t, _, only⟩ := individual z present
  exact different ((only x hz).trans (only y jz).symm)

/-- V–VI on the two trees in the realization used for X.3 §26. -/
theorem two_trees_one_kind :
    let treeKind := fun (x : Topic) (_ : Unit) => x = .tree ∨ x = .possibleTree
    (∃ d, exemplifies withSecondTree treeKind d .tree ∧ exemplifies withSecondTree treeKind d .possibleTree) ∧
    ¬ (∃ z, exemplifies withSecondTree treeKind (.individual z) .tree ∧
      exemplifies withSecondTree treeKind (.individual z) .possibleTree) := by
  apply common_predication (k := ())
  all_goals simp [withSecondTree, sample]

/-- VIII.1 and IX.1. The proposition judged may concern any of the world's
    relations. Merely entertaining a proposition involves no assertion. -/
inductive Stance where | affirm | deny | entertain deriving DecidableEq

def asserts (s : Stance) : Prop := s ≠ .entertain

def agrees (p : Prop) : Stance → Prop
  | .affirm => p
  | .deny => ¬ p
  | .entertain => True

def judgesTruly (p : Prop) (s : Stance) := asserts s ∧ agrees p s
def judgesFalsely (p : Prop) (s : Stance) := asserts s ∧ ¬ agrees p s

theorem judgment_of_absent (p : Prop) (absent : ¬ p) :
    judgesTruly p .deny ∧ judgesFalsely p .affirm ∧ ¬ judgesFalsely p .entertain := by
  have aff : judgesTruly p .affirm ↔ p := by simp [judgesTruly, asserts, agrees]
  have neg : judgesTruly p .deny ↔ ¬ p := by simp [judgesTruly, asserts, agrees]
  have opposed := truth_of_composition_and_division Stance.affirm Stance.deny p id (judgesTruly p) aff neg
  have falsehood := falsity_in_judgment Stance.affirm Stance.entertain asserts (agrees p) (judgesFalsely p)
    (fun _ => Iff.rfl) ⟨by simp [asserts], absent⟩ (fun h => h rfl)
  exact ⟨opposed.1.resolve_left (fun h => absent (aff.mp h)), falsehood⟩

/-- III.2. Distinct accounts can apply to precisely the same actual topics. -/
inductive Attribute where | one | trueThing | good deriving DecidableEq

def attribution (w : World α) (a : Attributes α) : Attribute → α → Prop
  | .one => actuallyUndivided w a
  | .trueThing => actuallyExistsAndIsRepresentable w a
  | .good => hasFittingFeature a

theorem attributes_distinct_and_convertible {w : World α} {a : Attributes α} (laws : AttributeLaws w a) :
    (Attribute.one ≠ .trueThing ∧ Attribute.one ≠ .good ∧ Attribute.trueThing ≠ .good) ∧
    ∀ k x, attribution w a k x ↔ w.existsHere x := by
  refine ⟨three_formally_distinct_properties .one .trueThing .good
    (fun k : Attribute => k = .trueThing) (fun k => k = .good) (by decide) (by decide) rfl, ?_⟩
  intro k x
  obtain ⟨o,t,g⟩ := actual_attributes laws x
  cases k <;> assumption

/-- XI.4. A privation's being represented as something evil under that
    description coexists with the transcendental goodness of real actuals. -/
theorem evil_and_actual_goodness {w : World α} {a : Attributes α} {Act : Type v}
    (s : System w a Act) (evil : α → Prop) {p : α} (intentional : w.isThoughtConstruct p)
    (loss : evil p) (intact : ¬ evil w.god) :
    ¬ (∀ x, w.canExist x → evil x) ∧ ¬ (∀ x, evil x → w.canExist x) ∧
      hasFittingFeature a w.god ∧ ¬ hasFittingFeature a p := by
  have nonreal := (s.intentional p).mp intentional
  have boundary := evil_is_not_a_transcendental w.god p w.canExist evil
    ⟨s.actualReal _ s.firstActual, intact⟩ ⟨loss, nonreal.2⟩
  exact ⟨boundary.1, boundary.2, (actual_attributes s.attributes _).2.2.mpr s.firstActual,
    fun h => nonreal.2 (s.actualReal _ ((actual_attributes s.attributes _).2.2.mp h))⟩

/-- VII.2. Represent the quantity and its mode of actually inhering as two
    descriptions. The extraordinary case supplies the witness to separation. -/
def quantityCircumstance : Bool → World Topic
  | false => sample
  | true => separatedQuantity

theorem separated_mode_of_inherence :
    (fun t => (quantityCircumstance t).existsHere .quantity) ≠
      (fun t => (quantityCircumstance t).isBorneBy .quantity .tree) ∧
    ¬ (∃ t, (quantityCircumstance t).isBorneBy .quantity .tree ∧ ¬ (quantityCircumstance t).existsHere .quantity) := by
  apply signs_of_distinction _ _ (fun (description : Bool → Prop) t => description t) true
  · simp [quantityCircumstance, separatedQuantity, sample]
  · intro t
    cases t
    · exact fun h => (sample_accident_laws.reception _ _ h).1
    · exact fun h => h.elim

theorem possible_tree_judgments :
    judgesTruly (sample.existsHere .possibleTree) .deny ∧ judgesFalsely (sample.existsHere .possibleTree) .affirm ∧
    ¬ judgesFalsely (sample.existsHere .possibleTree) .entertain ∧
    judgesTruly (sample.canExist .possibleTree) .affirm := by
  obtain ⟨_, potential, _⟩ := possible_tree_before_production
  obtain ⟨d, f, e⟩ := judgment_of_absent _ potential.2
  exact ⟨d, f, e, by simp [asserts], potential.1⟩

end Suarez.Integrated
