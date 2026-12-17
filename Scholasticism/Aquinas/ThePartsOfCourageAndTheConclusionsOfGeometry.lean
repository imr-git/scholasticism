import Scholasticism.Aquinas.MoralHabitDistinctions
import Scholasticism.Aquinas.MoralHabitGrowth
import Scholasticism.Aquinas.PartsOfFortitude

namespace Aquinas.ThePartsOfCourageAndTheConclusionsOfGeometry

/-- The fact that distinct applications have the same unifying aspect rules
out identifying each application as a distinct habit merely by its subject
matter. An injective classification by this one aspect is impossible. -/
theorem extending_a_habit_to_two_matters_does_not_split_the_specifying_aspect
    {A G : Type} (exercised : A → Prop) (aspect : A → G) (one : G) (a b : A)
    (scope : ∀ x, exercised x → aspect x = one) (ha : exercised a) (hb : exercised b) (two : a ≠ b) :
    (aspect a = aspect b) ∧ ¬ (∀ x y, exercised x → exercised y → aspect x = aspect y → x = y) := by
  obtain ⟨distinct,same⟩ := MoralHabitDistinctions.unity_of_a_habit_despite_many_applications
    exercised aspect one a b scope ha hb two
  exact ⟨same,fun injective => distinct (injective a b ha hb same)⟩

/-- Improvements may be successive in one subject. At each stage one
form is held, and positive possession precedes the threshold of firmness. -/
theorem gradual_firmness_can_have_an_imperfect_first_stage_of_the_very_same_habit
    {Form : Type} (habit : Form) (needed : Nat) (several : 1 < needed) :
    ∃ stage : Nat → Form × Nat, (∀ t, (stage t).1 = habit) ∧
      0 < (stage 1).2 ∧ (stage 1).2 < needed ∧ needed ≤ (stage needed).2 :=
  ⟨fun t => (habit,t),fun _ => rfl,(by decide : 0 < (1 : Nat)),several,Nat.le_refl _⟩

/-- The four components in Cicero's enumeration describe distinct demands
on an act. Distinct demands do not supply four numerically distinct habits
of fortitude in the person who satisfies them. -/
theorem every_named_work_of_fortitude_is_compatible_with_one_bearer_and_one_habit
    {H : Type} (fortitude : H) :
    ∃ possessed : PartsOfFortitude.Mode → PartsOfFortitude.Stage → H,
      ∀ p : PartsOfFortitude.Part, ∃ m s,
        PartsOfFortitude.component m s = p ∧ possessed m s = fortitude := by
  refine ⟨fun _ _ => fortitude, ?_⟩
  intro p
  obtain ⟨m,s,h⟩ := PartsOfFortitude.each_of_ciceros_four_parts_answers_a_distinct_work_of_fortitude.1 p
  exact ⟨m,s,h,rfl⟩

/-- A species can instantiate its genus on its own. An integral requirement
enters as something that must concur with other requirements of the act. -/
theorem what_is_one_species_under_a_genus_need_not_be_a_concurrent_part_of_every_instance :
    let first := fun x : Bool => x = true
    let second := fun x : Bool => x = false
    (∀ x, first x ∨ second x) ∧ (∀ x, ¬ (first x ∧ second x)) ∧
      ¬ (∀ x, first x ∨ second x → first x ∧ second x) := by
  dsimp
  constructor
  · intro x; cases x <;> simp
  · constructor
    · intro x h; cases h.1.symm.trans h.2
    · intro h; exact (by decide : true ≠ false) (h true (Or.inl rfl)).2

/-- In a lesser matter the same mode of firmness can be present while the
principal virtue's proper matter, mortal danger, is absent. -/
theorem sharing_fortitudes_mode_in_great_expenditure_does_not_make_expenditure_mortal_danger :
    let firm := fun _ : Bool => True
    let mortal := fun x : Bool => x = true
    (∃ x, firm x ∧ mortal x) ∧ (∃ y, firm y ∧ ¬ mortal y) :=
  ⟨⟨true,trivial,rfl⟩,⟨false,trivial,by decide⟩⟩

/-- The next learned conclusion extends an existing science in this
construction, with no change to its formal subject matter or identity. -/
theorem learning_a_further_conclusion_can_perfect_a_science_already_possessed
    {C Field : Type} (geometry : Field) (before : MoralHabitGrowth.Mastery C) (old fresh : C)
    (earlier : before.knows old) (newly : ¬ before.knows fresh) :
    ∃ after : Field × MoralHabitGrowth.Mastery C, after.1 = geometry ∧
      after.2.knows old ∧ after.2.knows fresh ∧ ¬ before.knows fresh ∧
      (∀ c, before.knows c → after.2.knows c) := by
  obtain ⟨larger,retains,learned,misses,_⟩ := MoralHabitGrowth.enlargement_by_new_conclusion before fresh newly
  exact ⟨(geometry,larger),rfl,retains old earlier,learned,misses,retains⟩

/-- Euclid I.32 gives a concrete dependency within one science. Once the
exterior angle equals the sum of the remote interiors, its straight-angle
relation with the adjacent interior yields the angle-sum conclusion. -/
theorem an_exterior_angle_result_serves_as_a_premise_for_a_further_geometrical_conclusion
    {Angle : Type} (add : Angle → Angle → Angle) (a b c exterior straight : Angle)
    (external : exterior = add a b) (adjacent : add exterior c = straight) :
    add (add a b) c = straight := external ▸ adjacent

end Aquinas.ThePartsOfCourageAndTheConclusionsOfGeometry
