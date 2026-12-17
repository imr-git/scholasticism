import Scholasticism.Aquinas.TheMeasureOfHealthAndThePetitionForFaith

namespace Aquinas.AddingAConclusionAndWarmingWhatIsAlreadyWarm

/-- Two changes of extensive magnitude, one with and one without an
increment of matter. These coordinates model the reply's counterexample. -/
theorem a_larger_occupied_volume_does_not_entail_extra_matter
    (matter volume : Nat) :
    ∃ added rarefied : Nat × Nat, matter < added.1 ∧ volume < added.2 ∧
        rarefied.1 = matter ∧ volume < rarefied.2 :=
  ⟨(matter+1,volume+1),(matter,volume+1),by simp,by simp,rfl,by simp⟩

/-- Already warm throughout: a strictly hotter state of every part leaves
the extension of the predicate 'is warm' unchanged. -/
theorem stronger_heat_can_leave_exactly_the_same_parts_warm
    {Part : Type} (heat : Part → Nat) (warm : ∀ p, 0 < heat p) :
    ∃ later : Part → Nat, (∀ p, heat p < later p) ∧ (∀ p, 0 < later p ↔ 0 < heat p) :=
  ⟨fun p => heat p + 1, fun p => Nat.lt_succ_self (heat p), fun p => ⟨fun _ => warm p, fun _ => Nat.zero_lt_succ _⟩⟩

/-- Extending the reach of cold across a body, or adjoining a second
body at the original temperature, need not intensify the first. -/
theorem extending_cold_to_a_further_part_can_leave_the_original_part_as_cold
    {P : Type} [DecidableEq P] (first second : P) (separate : first ≠ second)
    (degree : Nat) (present : 0 < degree) :
    ∃ before after : P → Nat, before first = degree ∧ after first = degree ∧
      before second = 0 ∧ 0 < after second := by
  refine ⟨fun p => if p = first then degree else 0, fun _ => degree, ?_,rfl,?_,present⟩
  · simp
  · simp [Ne.symm separate]

/-- On the supposition that an added feature alters the specifying mark, a
change in that mark cannot explain an increase within the original kind. -/
theorem altering_what_defines_a_colour_cannot_yield_more_of_that_same_colour
    {X : Type} (colour : X → Nat) (pale stillPale white : X)
    (unchanged : colour stillPale = colour pale) (transition : colour white ≠ colour pale) :
    ¬ (colour white = colour stillPale) := by
  have h := TheMeasureOfHealthAndThePetitionForFaith.changing_the_specifying_number_loses_the_kind_while_other_changes_can_preserve_it
    colour pale stillPale white (colour pale) rfl unchanged transition
  exact fun equal => h.2 (equal.trans h.1)

/-- The same stock of knowledge permits an enlargement in either direction.
Nothing in knowing a new conclusion alone guarantees greater facility. -/
theorem one_science_can_gain_a_conclusion_or_gain_facility_at_fixed_extension
    {C : Type} (start : MoralHabitGrowth.Mastery C) (newClaim : C) (unlearned : ¬ start.knows newClaim) :
    (∃ after : MoralHabitGrowth.Mastery C, (∀ p, start.knows p → after.knows p) ∧
        after.knows newClaim ∧ after.readiness = start.readiness) ∧
    (∃ after : MoralHabitGrowth.Mastery C, after.knows = start.knows ∧ start.readiness < after.readiness) := by
  obtain ⟨a,old,newly,_,same⟩ := MoralHabitGrowth.enlargement_by_new_conclusion start newClaim unlearned
  obtain ⟨x,y,_,hy,hx,inc⟩ := MoralHabitGrowth.same_extension_different_readiness start.knows start.readiness
  exact ⟨⟨a,old,newly,same.symm⟩,⟨y,hy,hx ▸ inc⟩⟩

/-- Before receipt (none) and further participation (some) have different
conditions, although each transition has an effect in the patient. -/
theorem receiving_whiteness_and_deepening_it_begin_in_different_states
    (degree : Nat) :
    (none : Option Nat) ≠ some degree ∧ some degree ≠ some (degree+1) ∧
      (some degree).isSome = (some (degree+1)).isSome := by
  simp
  omega

/-- The simple predicate of health requires all parts to be well disposed.
A suitably ordered improvement can still leave this condition true. -/
theorem extending_health_to_one_part_cannot_compensate_for_another_unsound_part
    {P : Type} (sound : P → Prop) (well ill : P) (hw : sound well) (hi : ¬ sound ill) :
    (∃ p, sound p) ∧ ¬ (∀ p, sound p) :=
  ⟨⟨well,hw⟩, fun whole => hi (whole ill)⟩

/-- A path of twice the length traversed in twice the time can retain the
old rate. At fixed distance a shorter positive traversal time yields a
different rate, as comparison by cross multiplication shows. -/
theorem a_longer_journey_and_a_quicker_journey_have_different_measures
    (d t : Nat) (positive : 0 < d) :
    (d+d)*t = d*(t+t) ∧ d*t < d*(t+1) := by
  constructor
  · rw [Nat.add_mul, Nat.mul_add]
  · rw [Nat.mul_succ]; omega

end Aquinas.AddingAConclusionAndWarmingWhatIsAlreadyWarm
