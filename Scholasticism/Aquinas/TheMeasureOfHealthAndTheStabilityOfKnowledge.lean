import Scholasticism.Aquinas.MoralHabit
import Scholasticism.Aquinas.FormsAndEnds

namespace Aquinas.TheMeasureOfHealthAndTheStabilityOfKnowledge

/-- The proposed partition makes what is adventitious first-species and excludes
the natural from that species. An acquired figure and natural health refute the
two directions separately. The order objection is independent of both examples. -/
theorem acquired_shape_and_natural_health_cross_the_proposed_division
    {Q : Type} (natural first : Q → Prop) (shape health : Q)
    (shaped : ¬ natural shape ∧ ¬ first shape) (sound : natural health ∧ first health) :
    ¬ (∀ q, ¬ natural q → first q) ∧ ¬ (∀ q, first q → ¬ natural q) := by
  exact ⟨fun h => shaped.2 (h shape shaped.1), fun h => h health sound.2 sound.1⟩

theorem ranking_natural_qualities_ahead_of_all_acquired_ones_conflicts_with_putting_an_acquired_kind_first
    {Q : Type} (rank : Q → Nat) (acquired natural : Q)
    (naturalPrior : rank natural < rank acquired) :
    ¬ (∀ q, rank acquired ≤ rank q) := by
  exact fun h => (Nat.not_le_of_lt naturalPrior) (h natural)

inductive Respect where
  | nature | activeOrPassiveCapacity | affection | quantity
  deriving DecidableEq

def considersChange : Respect → Bool
  | .quantity => false
  | _ => true

def measuresFitness : Respect → Bool
  | .nature => true
  | _ => false

/-- Possibility of change is shared by the first three kinds. Assessment of
whether the mode fits this nature distinguishes the first in Aquinas's account. -/
theorem ease_of_change_cannot_do_the_work_of_evaluation_by_the_subjects_nature :
    (∀ r, measuresFitness r = true → considersChange r = true) ∧
    ¬ (∀ r, considersChange r = true → measuresFitness r = true) ∧
    (∀ r, measuresFitness r = true ↔ r = .nature) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    cases r <;> decide
  · exact fun h => (by decide : measuresFitness .affection ≠ true) (h .affection rfl)
  · intro r
    cases r <;> decide

/-- The numerical instantiation abstracts from physiology. The earlier theorem
on due measure explains how one and the same proportion can fit the nature of
one animal and fail to fit the nature of another (Physics VII, lecture 5). -/
theorem one_bodily_proportion_can_be_suitable_for_one_kind_of_animal_and_unsuitable_for_another
    {K : Type} (lion human : K) (due : K → Nat) (mixture : Nat)
    (adequate : mixture = due lion) (deficient : mixture < due human) :
    lion ≠ human ∧ ¬ (∀ k, mixture = due k) := by
  have h := FormsAndEnds.the_same_measure_can_be_due_to_one_subject_and_deficient_in_another
    lion human due mixture adequate deficient
  exact ⟨h.1, fun uniform => h.2.2 (uniform human)⟩

/-- The quality under consideration can be heat in either bearer. Assessment as
a disposition additionally requires a relation to what the bearer ought to be. -/
theorem the_presence_of_heat_in_two_subjects_does_not_settle_whether_both_are_well_disposed
    {S : Type} (warm habit fits ordered well : S → Prop) (a b : S)
    (both : warm a ∧ warm b) (ha : habit a) (right : fits a) (wrong : ¬ fits b)
    (orientation : ∀ s, habit s → ordered s)
    (norm : ∀ s, ordered s → fits s → well s) (needed : ∀ s, well s → fits s) :
    warm a ∧ warm b ∧ well a ∧ ¬ well b ∧ ¬ (∀ s, warm s → well s) := by
  have good := MoralHabit.habit_assessed_against_nature habit fits ordered well a orientation norm ha right
  have bad : ¬ well b := fun h => wrong (needed b h)
  exact ⟨both.1, both.2, good, bad, fun h => bad (h b both.2)⟩

/-- Under the account by degree an imperfect possession can be perfected. Under
the account by characteristic cause, health and science retain their kinds even
when an inveterate condition or a beginner's science receives the opposite name. -/
inductive Root where
  | bodilyCondition | science
  deriving DecidableEq

structure Possession where
  root : Root
  firmlyHeld : Bool

def causallyStable (s : Possession) : Bool := s.root == .science

theorem maturing_a_possession_and_changing_the_usual_name_do_not_change_its_characteristic_cause :
    let beginner : Possession := ⟨.science, false⟩
    let expert : Possession := ⟨.science, true⟩
    let chronic : Possession := ⟨.bodilyCondition, true⟩
    beginner.root = expert.root ∧ beginner.firmlyHeld ≠ expert.firmlyHeld ∧
    causallyStable beginner = true ∧ beginner.firmlyHeld = false ∧
    causallyStable chronic = false ∧ chronic.firmlyHeld = true := by decide

/-- A detectable feature of motion can mark an intrinsic difference of qualities
under a correspondence premise. The sign and what it indicates need not belong
to the same genus. Occasional stability alone lacks that correspondence. -/
theorem a_sign_can_identify_a_distinction_of_causes_without_being_the_cause_itself
    {Q : Type} (marked stableCause usuallyResists resistsToday : Q → Prop) (c : Q)
    (sign : ∀ q, marked q ↔ usuallyResists q)
    (explains : ∀ q, usuallyResists q ↔ stableCause q)
    (occasion : resistsToday c ∧ ¬ stableCause c) :
    (∀ q, marked q ↔ stableCause q) ∧ ¬ (∀ q, resistsToday q → marked q) := by
  have tracks := fun q => (sign q).trans (explains q)
  exact ⟨tracks, fun h => occasion.2 ((tracks c).mp (h c occasion.1))⟩

/-- Aquinas answers the second objection from his preceding analysis, and
reports that others answer it differently. An answer and a report of another
do not commit him to both accounts. -/
theorem reporting_another_solution_does_not_require_adopting_it_as_the_answer :
    let reported := fun _ : Bool => True
    let adopted := fun position : Bool => position = true
    reported true ∧ reported false ∧ adopted true ∧ ¬ adopted false ∧
    ¬ (∀ p, reported p → adopted p) := by
  exact ⟨trivial, trivial, rfl, by decide, fun h => (by decide : false ≠ true) (h false trivial)⟩

end Aquinas.TheMeasureOfHealthAndTheStabilityOfKnowledge
