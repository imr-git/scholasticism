import Scholasticism.Aquinas.ConcretePredication
import Scholasticism.Aquinas.TheColumnAndTheNewRelation

namespace Aquinas.TheNewPredicateAndTheUnchangedSubject

open Aquinas.ConcretePredication

/-- III.16.6 arg. 1, co., ad 1. Ordinary generation can bring a new
human subject into existence. Compare that case with a pre-existing
subject in whom humanity begins. The latter defeats the universal rule. -/
theorem a_beginning_of_humanity_can_accompany_either_a_new_subject_or_an_eternal_subject
    {P : Type} (child word : P) (human existsAt : P → Bool → Prop)
    (birth : Begins (human child) ∧ Begins (existsAt child))
    (eternal : ∀ t, existsAt word t) (prior : ¬ human word false) (now : human word true) :
    (Begins (human child) ∧ Begins (existsAt child)) ∧
    (Begins (human word) ∧ ¬ Begins (existsAt word)) ∧ child ≠ word := by
  have assumption := becoming_human_presupposes_no_beginning_of_the_subject
    (existsAt word) (human word) eternal prior now
  exact ⟨birth, assumption, fun same => assumption.2 (same ▸ birth.2)⟩

/-- III.16.6 arg. 2, ad 2. In the comparison with being on another's
right, it is enough for the other party to move. I.13.7 provides the
rule of new relative predication with the state of the named subject fixed. -/
theorem the_other_partys_motion_can_make_a_person_newly_on_the_right_while_he_stays_still
    (otherNowOnLeft onRight : Bool → Prop) (ownState : Bool → Bool)
    (before : ¬ otherNowOnLeft false) (after : otherNowOnLeft true)
    (relative : ∀ t, onRight t ↔ otherNowOnLeft t) (still : ownState false = ownState true) :
    Begins onRight ∧ ownState false = ownState true ∧
    ¬ (Begins onRight → ownState false ≠ ownState true) := by
  have result := Aquinas.Prima.the_animal_changes_the_columns_right_hand_designation_without_a_change_in_the_column
    Bool false true otherNowOnLeft onRight ownState before after relative still
  have newTitle : Begins onRight := ⟨result.1.1, result.1.2.1⟩
  exact ⟨newTitle, result.1.2.2, fun all => all newTitle result.1.2.2⟩

/-- III.16.6 arg. 3, ad 3. In the predicate "man" the eternal Son
is named with the further condition that he subsist in human nature.
Two predicates can denote him now without having begun together. -/
theorem two_designations_true_of_the_same_son_now_need_not_have_begun_together
    (isSon subsistsHumanly : Bool → Prop) (always : ∀ t, isSon t)
    (before : ¬ subsistsHumanly false) (now : subsistsHumanly true) :
    (isSon true ∧ subsistsHumanly true) ∧
    Begins (fun t => isSon t ∧ subsistsHumanly t) ∧ ¬ Begins isSon := by
  exact ⟨⟨always true, now⟩, ⟨fun h => before h.2, always true, now⟩, fun h => h.1 (always false)⟩

/-- III.16.6 s.c. The Johannine flesh is construed, with Athanasius,
as real humanity. The interpretation connects the assertion about
flesh to the human predicate at both endpoints of the comparison. -/
theorem the_reading_of_flesh_as_humanity_carries_the_johannine_becoming_to_the_human_predicate
    (flesh human : Bool → Prop) (john : Begins flesh) (interpretation : ∀ t, flesh t ↔ human t) :
    Begins human ∧ ¬ (∀ t, human t) := by
  have first := fun h => john.1 ((interpretation false).mpr h)
  exact ⟨⟨first, (interpretation true).mp john.2⟩, fun all => first (all false)⟩

end Aquinas.TheNewPredicateAndTheUnchangedSubject
