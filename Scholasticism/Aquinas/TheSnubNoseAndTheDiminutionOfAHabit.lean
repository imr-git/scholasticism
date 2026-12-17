import Scholasticism.Aquinas.MoralHabitLoss
import Scholasticism.Aquinas.AddingAConclusionAndWarmingWhatIsAlreadyWarm

namespace Aquinas.TheSnubNoseAndTheDiminutionOfAHabit

/-- The same opposed cause can stop short of destroying the habit or can
overcome it. The distinction concerns the degree of its effect. -/
theorem the_same_pressure_can_weaken_a_habit_before_it_overcomes_it
    (strength : Nat) (positive : 1 < strength) :
    (strength-1 < strength ∧ ¬ strength-1 = 0) ∧ strength-strength = 0 := by
  have weakened := MoralHabitLoss.diminution_is_on_the_way_to_loss
    (fun p : Nat => 0 < p) (fun p => strength-p < strength) (fun p => strength-p = 0)
    (fun p => strength ≤ p) 1 (by decide) (by omega) (by intros; omega) (by intros; omega)
  exact ⟨weakened, Nat.sub_self _⟩

/-- A narrower science after loss still contains the old common stock.
The article on addition supplies two states with proper inclusion. -/
theorem fewer_conclusions_and_less_facility_are_independent_ways_of_having_less
    {C : Type} (small : MoralHabitGrowth.Mastery C) (p : C) (misses : ¬ small.knows p) :
    (∃ broad : MoralHabitGrowth.Mastery C, (∀ q, small.knows q → broad.knows q) ∧
      broad.knows p ∧ ¬ small.knows p ∧ broad.readiness = small.readiness) ∧
    (∃ fluent : MoralHabitGrowth.Mastery C, fluent.knows = small.knows ∧
      small.readiness < fluent.readiness) := by
  obtain ⟨⟨b,allOld,newOne,facility⟩,intensity⟩ :=
    AddingAConclusionAndWarmingWhatIsAlreadyWarm.one_science_can_gain_a_conclusion_or_gain_facility_at_fixed_extension small p misses
  exact ⟨⟨b,allOld,newOne,misses,facility⟩,intensity⟩

/-- Both capacities belong to the same thing. The existence of an actual
increase alone does not entail the occurrence of an actual decrease. -/
theorem an_increasing_history_does_not_itself_contain_a_decrease :
    let degree := fun t : Nat => t+1
    (∃ t, degree t < degree (t+1)) ∧ ¬ (∃ t, degree (t+1) < degree t) := by
  dsimp
  exact ⟨⟨0,by decide⟩,by intro h; obtain ⟨t,h⟩ := h; omega⟩

/-- A single received form can be predicated of both stages while the
difference in degree comes wholly from a difference in reception. -/
theorem conditional_diminution_of_a_received_habit_needs_no_separate_subjectless_form
    {Form : Type} (one : Form) (capacity : Nat) (receiving : 0 < capacity) :
    ∃ before after : Form × Nat, before.1 = one ∧ after.1 = one ∧
      after.2 < before.2 ∧ 0 < after.2 :=
  ⟨(one,capacity+1),(one,capacity),rfl,rfl,Nat.lt_succ_self _,receiving⟩

/-- The abstract definition starts with a curvature and the concrete with
a nose. Reversing the order of presentation preserves the incidence relation. -/
theorem describing_the_curvature_of_a_nose_and_a_nose_with_curvature_preserves_incidence
    {Nose Curve : Type} (ofNose : Curve → Nose → Prop) :
    (∃ c n, ofNose c n) ↔ (∃ n c, ofNose c n) :=
  ⟨fun ⟨c,n,h⟩ => ⟨n,c,h⟩, fun ⟨n,c,h⟩ => ⟨c,n,h⟩⟩

/-- Curvature alone does not identify a snub thing, nor does being a nose
alone suffice. A curved staff and a straight nose witness the two failures. -/
theorem either_part_alone_fails_to_characterize_a_snub_nose :
    let nose := fun s : Bool × Bool => s.1 = true
    let curved := fun s : Bool × Bool => s.2 = true
    (∃ s, nose s ∧ ¬ curved s) ∧ (∃ s, curved s ∧ ¬ nose s) ∧ (∃ s, nose s ∧ curved s) :=
  ⟨⟨(true,false),rfl,by decide⟩,⟨(false,true),rfl,by decide⟩,⟨(true,true),rfl,rfl⟩⟩

end Aquinas.TheSnubNoseAndTheDiminutionOfAHabit
