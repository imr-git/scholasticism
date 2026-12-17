import Scholasticism.Aquinas.Simplicity
import Scholasticism.Aquinas.ScripturalSenses

namespace Aquinas.BodyAndBodilyLanguage

/-- I.3.1 co., first argument. An active unmoved mover exists by the
    first way. If every active bodily mover is itself moved, that mover
    cannot be bodily. -/
theorem the_first_way_excludes_a_body_as_its_unmoved_mover {E : Type}
    (moves : E → E → Prop) (body : E → Prop) (changed : E)
    (observed : ∃ m, moves m changed) (order : WellFounded moves)
    (physical : ∀ m e, body m → moves m e → ∃ p, moves p m) :
    ∃ r, Aquinas.Prima.InSeries moves r changed ∧ (¬ ∃ p, moves p r) ∧ ¬ body r := by
  obtain ⟨r, ⟨e, acts⟩, chain, first⟩ := Aquinas.Prima.first_way moves changed observed order
  exact ⟨r, chain, first, fun h => first (physical r e h acts)⟩

/-- I.3.1 co., third argument. A living body's principle of life is
    nobler than it. A lifeless body is surpassed by a living body. The
    two cases exclude bodily nature from the unsurpassed being. -/
theorem neither_a_living_nor_a_lifeless_body_can_be_unsurpassed {E : Type}
    (g : E) (body lives : E → Prop) (nobler : E → E → Prop) (highest : ¬ ∃ y, nobler y g)
    (byLife : ∀ x, body x → lives x → ∃ soul, nobler soul x)
    (byLivingBody : ∀ x, body x → ¬ lives x → ∃ y, body y ∧ lives y ∧ nobler y x) : ¬ body g := by
  intro hg
  by_cases alive : lives g
  · exact highest (byLife g hg alive)
  · obtain ⟨y, _, _, better⟩ := byLivingBody g hg alive
    exact highest ⟨y, better⟩

/-- I.3.1 s.c. The words of John 4 provide the spiritual predicate. Its
    incompatibility with being bodily is a separate ontological premise. -/
theorem the_spiritual_predication_in_john_excludes_bodily_nature {E : Type}
    (g : E) (spirit body : E → Prop) (john : spirit g)
    (incompatible : ∀ x, spirit x → ¬ body x) : ¬ body g ∧ ¬ (∀ x, spirit x → body x) :=
  ⟨incompatible g john, fun all => incompatible g john (all g john)⟩

inductive Measure where | depth | height | length | breadth deriving DecidableEq
inductive Meaning where
  | hiddenKnowledge | excellence | duration | love
  | incomprehensibility | penetratingPower | protection
  deriving DecidableEq

def firstReading : Measure → Meaning
  | .depth => .hiddenKnowledge
  | .height => .excellence
  | .length => .duration
  | .breadth => .love

def dionysianReading : Measure → Option Meaning
  | .depth => some .incomprehensibility
  | .length => some .penetratingPower
  | .breadth => some .protection
  | .height => none

/-- I.3.1 ad 1. Each of the three correspondences expressly attributed
    to Dionysius differs from the first gloss. The source gives no second
    gloss for height here. Both glosses signify modes of divine power. -/
theorem the_two_readings_of_job_distinguish_their_spiritual_referents :
    (∀ d m, dionysianReading d = some m → m ≠ firstReading d) ∧
      (∀ d, dionysianReading d = none ↔ d = .height) := by
  constructor
  · intro d m h
    cases d <;> cases m <;> simp_all [firstReading, dionysianReading]
  · intro d
    cases d <;> simp [dionysianReading]

/-- I.3.1 arg. 2, ad 2. The charge of dominion in Genesis is read as a
    clue to the respect in which the creature images God. If the
    intellect is incorporeal, being the image in this respect supplies
    no bodily figure. -/
theorem dominion_can_specify_an_incorporeal_respect_of_likeness {F : Type}
    (intellect shape : F) (basisOfRule image bodily : F → Prop)
    (dominion : basisOfRule intellect) (genesis : ∀ f, basisOfRule f → image f)
    (reason : ¬ bodily intellect) (figure : bodily shape) :
    (∃ f, image f ∧ ¬ bodily f) ∧ intellect ≠ shape :=
  ⟨⟨intellect, genesis intellect dominion, reason⟩, fun eq => reason (eq.symm ▸ figure)⟩

/-- I.3.1 ad 3. Specialize I.1.10's parabolic reading to the eyes of the
    Lord. The named bodily part signifies intellectual vision by its act. -/
theorem the_eyes_of_the_lord_signify_intellectual_vision_without_an_organ {W T : Type}
    (eyes : W) (vision organ : T) (intended : W → T) (literal : W → T → Prop)
    (operation : intended eyes = vision) (reading : ∀ w t, literal w t ↔ intended w = t)
    (different : vision ≠ organ) : literal eyes vision ∧ ¬ literal eyes organ :=
  Aquinas.ScripturalSenses.the_arm_signifies_operative_power_in_the_literal_sense
    eyes vision organ intended literal operation reading different

/-- I.3.1 arg. 4, ad 4. Sitting and standing have distinct spiritual
    referents. An image of posture supplies no entailment to bodily
    position without a premise transferring the spatial feature. -/
theorem posture_words_can_express_authority_and_strength_without_spatial_position {W T : Type}
    (sitting standing : W) (authority strength : T) (means : W → T)
    (spatial : T → Prop) (one : means sitting = authority) (two : means standing = strength)
    (stableRule : ¬ spatial authority) (overcomes : ¬ spatial strength) (distinct : authority ≠ strength) :
    ¬ spatial (means sitting) ∧ ¬ spatial (means standing) ∧ sitting ≠ standing :=
  ⟨one ▸ stableRule, two ▸ overcomes, fun eq => distinct (one.symm.trans ((congrArg means eq).trans two))⟩

/-- I.3.1 arg. 5, ad 5. Approach by affection is compatible with no
    spatial distance being traversed. Distinguish the two changes. -/
theorem approach_in_affection_can_leave_place_unchanged :
    ∃ (place : Bool → Unit) (towardGod : Bool → Prop),
      place false = place true ∧ ¬ towardGod false ∧ towardGod true :=
  ⟨fun _ => (), fun t => t = true, rfl, Bool.noConfusion, rfl⟩

end Aquinas.BodyAndBodilyLanguage
