import Scholasticism.Aquinas.MoralVirtueSpecies
import Scholasticism.Aquinas.MoralHabitDistinctions
import Scholasticism.Aquinas.MoralVirtueSubjects

namespace Aquinas.OneRuleAndTheManyWaysOfReceivingIt

/-- A common director does not force two appetitive objects with distinct
formal relations to reason into a single species of habitual inclination. -/
theorem one_director_of_contingent_actions_can_govern_two_specifically_distinct_inclinations
    {H R S P : Type} (relation : H → R) (species : H → S) (directs : P → H → Prop)
    (prudence : P) (courage temperance : H) (common : directs prudence courage ∧ directs prudence temperance)
    (objects : relation courage ≠ relation temperance) (specifies : ∀ x y, species x = species y → relation x = relation y) :
    (directs prudence courage ∧ directs prudence temperance) ∧ species courage ≠ species temperance ∧
    ¬ (∀ p x y, directs p x → directs p y → species x = species y) := by
  have distinct := MoralVirtueSpecies.different_relations_to_reason_specify_habits
    relation species courage temperance objects specifies
  exact ⟨common,distinct,fun all => distinct (all prudence courage temperance common.1 common.2)⟩

/-- Compare two laws of production. The univocal one fixes the species
for either recipient. Under a different law, one agent can give specifically
different results according to what the recipient can receive. -/
theorem univocal_communication_and_diverse_reception_have_different_consequences_for_species :
    let univocal := fun (_recipient : Bool) => true
    let received := fun (recipient : Bool) => recipient
    (∀ x y, univocal x = univocal y) ∧ received false ≠ received true ∧
    ¬ (∀ x y, received x = received y) := by
  exact ⟨fun _ _ => rfl,by decide,fun h => (by decide : false ≠ true) (h false true)⟩

/-- The generic feature can be identical, even when the specifying formal
objects differ. This models the second reply without appealing to differences
in the physical material of the deed. -/
theorem sharing_the_rational_measure_as_a_genus_does_not_cancel_a_difference_of_formal_object
    {H S O G : Type} (species : H → S) (character : S → O) (formalObject : H → O) (genus : O → G)
    (first second : H) (account : ∀ h, formalObject h = character (species h))
    (contrast : formalObject first ≠ formalObject second) (shared : genus (formalObject first) = genus (formalObject second)) :
    genus (formalObject first) = genus (formalObject second) ∧ species first ≠ species second ∧
    ¬ (∀ h k, genus (formalObject h) = genus (formalObject k) → species h = species k) := by
  have differing := MoralHabitDistinctions.formal_object_distinguishes_habits species character formalObject first second account contrast
  exact ⟨shared,differing,fun h => differing (h first second shared)⟩

/-- A virtue can reach a second power by its effects and still fail to be
the very disposition having its principal subject in that second power. -/
theorem effects_across_two_powers_do_not_collapse_the_habits_principally_seated_in_them
    {H P : Type} (subject : H → P) (reaches : H → P → Prop) (v w : H) (first second : P)
    (primary : subject v = first) (other : subject w = second) (acts : reaches v second) (distinct : first ≠ second) :
    reaches v second ∧ v ≠ w := by
  have pair := MoralVirtueSubjects.one_principal_subject_multiple_effects subject reaches v first second primary acts distinct
  exact ⟨pair.1,fun eq => pair.2 ((congrArg subject eq).trans other)⟩

/-- Numbering occasions produces indefinitely many proximate ends in each
of two species. A single ultimate end is compatible with both species. -/
theorem infinitely_repeatable_proximate_ends_can_have_two_specific_forms_and_one_ultimate_end :
    let kind := fun e : Bool × Nat => e.1
    let ultimate := fun (_e : Bool × Nat) => ()
    (∀ b : Bool, ∀ i j : Nat, i ≠ j → (b,i) ≠ (b,j) ∧ kind (b,i) = kind (b,j)) ∧
    (∀ e f, ultimate e = ultimate f) ∧ kind (true,0) ≠ kind (false,0) := by
  exact ⟨fun b _ _ h => ⟨fun eq => h (congrArg (fun t : Bool × Nat => t.2) eq),rfl⟩,
    fun _ _ => rfl,by decide⟩

end Aquinas.OneRuleAndTheManyWaysOfReceivingIt
