import Scholasticism.Aquinas.MoralHabitGrowth
import Scholasticism.Aquinas.SubjectsOfFaithDisputed

namespace Aquinas.TheMeasureOfHealthAndThePetitionForFaith

/-- In the human/elephant comparison one and the same magnitude can reach
one standard and fall short of another. -/
theorem the_same_magnitude_can_be_large_for_one_kind_of_animal_only
    (human elephant : Nat) (standards : human < elephant) :
    ∃ size, human ≤ size ∧ ¬ elephant ≤ size :=
  ⟨human, Nat.le_refl _, Nat.not_le_of_lt standards⟩

/-- Luke supplies the petition. Its evidential force here depends upon
the admissibility of the requested increase in a habit already possessed. -/
theorem a_possible_strengthening_of_faith_preserves_its_formal_object
    {S T : Type} (authority : S → T) (adhesion : S → Nat) (truth : T) (now : S)
    (believes : authority now = truth)
    (petitionPossible : ∃ later, authority later = truth ∧ adhesion now < adhesion later) :
    ∃ later, authority now = authority later ∧ adhesion now ≠ adhesion later := by
  obtain ⟨later, sameTruth, stronger⟩ := petitionPossible
  exact ⟨later, SubjectsOfFaithDisputed.preferring_one_authority_above_all_others_leaves_open_the_firmness_of_adhesion
    authority adhesion now later truth ⟨believes, sameTruth⟩ (Nat.ne_of_lt stronger)⟩

/-- The defining mark determines membership. One may vary features other
than this mark without varying species. -/
theorem changing_the_specifying_number_loses_the_kind_while_other_changes_can_preserve_it
    {X : Type} (mark : X → Nat) (x y z : X) (n : Nat)
    (original : mark x = n) (preserved : mark y = mark x) (changed : mark z ≠ mark x) :
    mark y = n ∧ mark z ≠ n := by
  exact ⟨preserved.trans original, fun hz => changed (hz.trans original.symm)⟩

/-- The same ordered end can specify two motions with different speeds. -/
theorem two_motions_toward_the_same_terminus_can_differ_in_speed
    {End : Type} (goal : End) (v : Nat) :
    ∃ slow fast : End × Nat, slow.1 = goal ∧ fast.1 = goal ∧ slow.2 < fast.2 :=
  ⟨(goal,v), (goal,v+1), rfl, rfl, Nat.lt_succ_self _⟩

/-- An ordered interval models healthy latitude up to a limit. Restricting the
name to the optimum instead collapses degrees among healthy cases. -/
theorem health_can_admit_relaxation_within_a_limit_which_a_unique_optimum_cannot
    (floor best : Nat) (latitude : floor < best) :
    (∃ d, floor ≤ d ∧ d < best) ∧ ¬ (floor ≤ best+1 ∧ best+1 ≤ best) ∧
      (∀ i j : Nat, i = best → j = best → ¬ i < j) := by
  exact ⟨⟨floor, Nat.le_refl _, latitude⟩, by omega, by intros; omega⟩

/-- The absolute magnitudes of two pairs can differ although both instantiate
the double in precisely the same ratio. -/
theorem doubling_the_terms_of_a_double_preserves_the_exact_relation
    (small : Nat) (positive : 0 < small) :
    ∃ a b c d : Nat, a < c ∧ b < d ∧ b = 2*a ∧ d = 2*c :=
  ⟨small, 2*small, 2*small, 4*small, by omega, by omega, rfl, by omega⟩

/-- The kind of the subject and the content known are fixed. Natural or
acquired aptitude can affect the mode of possession. -/
theorem equal_knowledge_in_members_of_one_species_can_be_held_unequally
    {Claim Kind : Type} (species : Kind) (content : Claim → Prop) (n : Nat) :
    ∃ x y : Kind × MoralHabitGrowth.Mastery Claim,
      x.1 = species ∧ y.1 = species ∧ x.2.knows = content ∧ y.2.knows = content ∧ x.2.readiness < y.2.readiness := by
  obtain ⟨x,y,hx,hy,_,h⟩ := MoralHabitGrowth.same_extension_different_readiness content n
  exact ⟨(species,x), (species,y), rfl,rfl,hx,hy,h⟩

/-- Per posterius: altered sensible conditions may carry a change of health,
although a change between such conditions need not always affect health. -/
theorem an_indirect_change_of_health_occurs_at_a_boundary_of_sensible_conditions
    (t : Nat) (positive : 0 < t) :
    ((0 : Nat) ≤ t ∧ t ≤ t) ∧ (t ≤ t ∧ ¬ t+1 ≤ t) ∧ 0 ≠ t := by omega

end Aquinas.TheMeasureOfHealthAndThePetitionForFaith
