import Scholasticism.Aquinas.TheWoundedTravellerAndThreeSensesOfNaturalGood

namespace Aquinas.SubtractionByMeasureAndObstructionOfAStandingCapacity

/-- I-II.85.2, arg. 1. The objection presupposes subtraction of a determinate magnitude. The Aristotelian example of repeated halves leaves a unit numerator and a growing positive denominator. Neither calculation is itself a law of moral loss. -/
theorem a_finite_store_can_be_exhausted_by_equal_units_while_the_denominator_of_the_dyadic_remainder_grows_at_every_finite_step
    (stock steps : Nat) :
    stock - stock = 0 ∧ (0 < 2 ^ steps ∧ 2 ^ steps < 2 ^ (steps + 1)) := by
  have h := Nat.two_pow_pos steps
  exact ⟨Nat.sub_self _,h,by rw [Nat.pow_succ]; omega⟩

/-- I-II.85.2, ad 1. The subtraction argument fails for an unchanged root and accumulating impediments. The construction allows any finite number of obstacles without reaching a rootless state. -/
theorem one_more_obstacle_can_always_be_added_without_spending_one_more_unit_of_the_rational_capacity_it_obstructs
    (n : Nat)
    (rootRemains : Nat → Prop)
    (standing : rootRemains 0)
    (obstacleOnly : ∀ k, rootRemains k → rootRemains (k + 1)) :
    rootRemains n ∧ (∃ later, n < later ∧ rootRemains later) := by
  have all : ∀ k, rootRemains k := by
    intro k
    induction k with
    | zero => exact standing
    | succ k ih => exact obstacleOnly k ih
  exact ⟨all n,⟨n+1,Nat.lt_succ_self n,all (n+1)⟩⟩

/-- I-II.85.2, arg. 2. The objector models natural good on a uniform body such as water. Removing some uniform parts reaches the entire parcel only if all the parts can be removed together. -/
theorem the_homogeneous_parts_objection_requires_all_remaining_parts_to_be_removable_in_the_same_sense
    {B : Type}
    (parcel : B)
    (part : B → B → Prop)
    (removable : B → Prop)
    (removedTogether : B → Prop)
    (uniform : ∀ p, part p parcel → removable p)
    (joint : (∀ p, part p parcel → removable p) → removedTogether parcel) :
    removedTogether parcel := joint uniform

/-- I-II.85.2, ad 2. The relation has two respects even if the inclination is one. Harm on the side of attainment need not be destruction on the side of its foundation. -/
theorem one_natural_inclination_can_retain_its_rational_foundation_and_be_less_able_to_reach_its_end
    {I : Type}
    (inclination : I)
    (rooted impeded diminishedAtEnd destroyedAtRoot : I → Prop)
    (foundation : rooted inclination)
    (hindrance : impeded inclination)
    (result : ∀ i, impeded i → diminishedAtEnd i)
    (persistence : ∀ i, rooted i → ¬ destroyedAtRoot i) :
    (diminishedAtEnd inclination ∧ ¬ destroyedAtRoot inclination) ∧ ¬ (∀ i, diminishedAtEnd i → destroyedAtRoot i) := by
  have d := result _ hindrance
  have n := persistence _ foundation
  exact ⟨⟨d,n⟩,fun all => n (all _ d)⟩

/-- I-II.85.2, arg. 3. The objector appeals to a person unable to regain virtue and analogizes to blindness. It assumes an unimpeded bridge from capacity to actual restoration under the given conditions. -/
theorem inference_from_an_absent_exercise_to_an_absent_capacity_requires_a_power_to_be_reducible_to_act_under_present_conditions
    {P : Type}
    (person : P)
    (canBeRestored hasRoot : P → Prop)
    (state : ¬ canBeRestored person)
    (bridge : ∀ p, hasRoot p → canBeRestored p) :
    ¬ hasRoot person := fun h => state (bridge _ h)

/-- I-II.85.2, ad 3. In the theological case conscience bears witness to a retained orientation, though the act restoring virtue requires grace. In the sensory analogy sight requires a functioning organ. -/
theorem the_analogy_of_remorse_and_of_the_blind_subject_distinguishes_a_radical_aptitude_from_the_conditions_for_its_exercise
    {P : Type}
    (judged blind : P)
    (remorse retainsRoot grace restored speciesSight organ sees : P → Prop)
    (conscience : remorse judged)
    (sign : ∀ p, remorse p → retainsRoot p)
    (condition : ∀ p, restored p → grace p)
    (absent : ¬ grace judged)
    (animal : speciesSight blind)
    (blindness : ¬ organ blind)
    (use : ∀ p, sees p → organ p) :
    (retainsRoot judged ∧ ¬ restored judged) ∧ (speciesSight blind ∧ ¬ sees blind) := ⟨⟨sign _ conscience,fun r => absent (condition _ r)⟩,⟨animal,fun s => blindness (use _ s)⟩⟩

/-- I-II.85.2, s. c.. Augustine’s account of evil presupposes a good bearer. The further exhaustiveness and exclusion premises in Aquinas identify which good can bear a fault. -/
theorem if_a_fault_can_inhere_only_in_a_good_and_cannot_inhere_in_opposed_virtue_or_grace_its_remaining_subject_must_be_a_natural_good
    {G : Type}
    (bears good natural virtue grace : G → Prop)
    (subject : ∃ g, good g ∧ bears g)
    (division : ∀ g, good g → natural g ∨ virtue g ∨ grace g)
    (opposed : ∀ g, bears g → ¬ virtue g ∧ ¬ grace g) :
    ∃ g, natural g ∧ bears g := by
  obtain ⟨g,h,b⟩ := subject
  rcases division g h with n | v | gr
  · exact ⟨g,n,b⟩
  · exact False.elim ((opposed g b).1 v)
  · exact False.elim ((opposed g b).2 gr)

/-- I-II.85.2, co.. Aquinas rejects a model forcing successive losses to decrease. The fault presupposes reason, so a larger later obstacle is compatible with preservation of the natural root. -/
theorem an_agent_capable_of_fault_still_has_the_rational_root_of_virtue_even_when_a_later_graver_fault_adds_a_greater_impediment
    {P : Type}
    (person : P)
    (capable rational root impeded : P → Prop)
    (earlier later : Nat)
    (subject : capable person)
    (needed : ∀ p, capable p → rational p)
    (obstacle : impeded person)
    (nature : ∀ p, rational p → root p)
    (graver : earlier < later) :
    (impeded person ∧ root person) ∧ earlier < later ∧ ¬ later ≤ earlier := by
  have r := Aquinas.MoralWounds.impediments_leave_the_natural_root_of_virtue rational root impeded person (needed _ subject) obstacle nature
  exact ⟨r,graver,Nat.not_le_of_lt graver⟩

end Aquinas.SubtractionByMeasureAndObstructionOfAStandingCapacity
