import Scholasticism.Aquinas.MoralVirtueSubjects
import Scholasticism.Aquinas.PrudenceIntegralParts

namespace Aquinas.TheOrderOfRecollectionAndThePartsOfPrudence

inductive Faculty where | reason | image | appetite deriving DecidableEq
inductive Work where | judgment | feeling deriving DecidableEq

def contributes : Faculty → Work → Bool
  | .reason, _ => true
  | .image, .judgment | .appetite, .feeling => true
  | _, _ => false

def terminus : Work → Faculty | .judgment => .reason | .feeling => .appetite

/-- Reason's command can engage imagination and appetite while the two
works end in different powers. Common responsiveness does not identify
the seat of the perfection that completes the good exercise. -/
theorem a_preparatory_image_and_a_directed_appetite_can_contribute_on_opposite_sides_of_completion :
    contributes .reason .judgment = true ∧ contributes .reason .feeling = true ∧
    (contributes .image .judgment = true ∧ terminus .judgment ≠ .image) ∧
    (contributes .appetite .feeling = true ∧ terminus .feeling = .appetite) ∧
    ¬ (∀ f w, contributes f w = true → terminus w = f) := by
  exact ⟨rfl,rfl,⟨rfl,by decide⟩,⟨rfl,rfl⟩,fun h =>
    (by decide : terminus .judgment ≠ .image) (h .image .judgment rfl)⟩

/-- The twofold division of the counterauthority excludes a principal
virtue in an internal sense if the two power assignments are exhaustive. -/
theorem the_intellectual_and_appetitive_division_excludes_an_independent_virtue_in_an_internal_sense
    {H : Type} (virtue intellectual moral : H → Prop) (subject : H → Faculty)
    (division : ∀ h, virtue h → intellectual h ∨ moral h)
    (knowing : ∀ h, intellectual h → subject h = .reason)
    (choosing : ∀ h, moral h → subject h = .appetite) :
    ∀ h, subject h = .image → ¬ virtue h := by
  intro h place v
  cases division h v with
  | inl i => exact (by decide : Faculty.image ≠ .reason) (place.symm.trans (knowing h i))
  | inr m => exact (by decide : Faculty.image ≠ .appetite) (place.symm.trans (choosing h m))

/-- In an acquired path a cue can recall its successor and that second
cue a later item. Fixing the order under a particular practice does not
license reversing a particular succession. -/
theorem following_two_trained_cues_establishes_an_order_without_guaranteeing_its_reverse
    {C : Type} (next : C → C) (first middle last : C)
    (firstLink : next first = middle) (secondLink : next middle = last)
    (distinct : first ≠ last) :
    next (next first) = last ∧ next middle ≠ first ∧
    ¬ (∀ x y, next x = y → next y = x) := by
  have reverse : next middle ≠ first := fun eq => distinct (eq.symm.trans secondLink)
  exact ⟨(congrArg next firstLink).trans secondLink,reverse,fun all => reverse (all first middle firstLink)⟩

/-- A familiar sequence of images can aid an exercise without finishing
the judgment of truth. Training can be real even when its operation is
annexed to another habit. -/
theorem an_order_formed_by_practice_may_aid_judgment_without_becoming_its_principal_virtue
    {H : Type} (practice ordered annexed principal aids : H → Prop) (h : H)
    (acquired : practice h) (custom : ∀ x, practice x → ordered x)
    (relation : ∀ x, practice x → annexed x) (place : ∀ x, principal x → ¬ annexed x)
    (service : ∀ x, ordered x → aids x) :
    (ordered h ∧ aids h) ∧ ¬ principal h ∧ ¬ (∀ x, aids x → principal x) := by
  have disposition := MoralVirtueSubjects.trained_memory_is_annexed_to_intellectual_habit
    practice ordered annexed principal h acquired custom relation place
  have help := service h disposition.1
  exact ⟨⟨disposition.1,help⟩,disposition.2,fun all => disposition.2 (all h help)⟩

/-- Remembering two cases is a necessary contribution to the experienced
judgment in this argument. An agent who recalls the same pair yet judges
badly shows why good memory alone cannot be a species of prudence. -/
theorem remembering_the_same_particulars_leaves_open_whether_the_agent_judges_prudently
    {P E : Type} (experienced wellJudges : P → Prop) (remembers : P → E → Prop)
    (prudent rash : P) (sound : wellJudges prudent) (mistake : ¬ wellJudges rash)
    (contingent : ∀ p, wellJudges p → experienced p)
    (accumulated : ∀ p, experienced p → ∃ e f, remembers p e ∧ remembers p f ∧ e ≠ f)
    (shared : ∀ e, remembers prudent e → remembers rash e) :
    (∃ e f, remembers prudent e ∧ remembers prudent f ∧ remembers rash e ∧ remembers rash f ∧ e ≠ f) ∧
    ¬ (∀ p, (∃ e f, remembers p e ∧ remembers p f ∧ e ≠ f) → wellJudges p) := by
  obtain ⟨e,f,he,hf,ne⟩ := PrudenceIntegralParts.experience_of_contingent_cases_requires_remembered_particulars
    experienced wellJudges remembers prudent sound contingent accumulated
  exact ⟨⟨e,f,he,hf,shared e he,shared f hf,ne⟩,fun all => mistake (all rash ⟨e,f,shared e he,shared f hf,ne⟩)⟩

end Aquinas.TheOrderOfRecollectionAndThePartsOfPrudence
