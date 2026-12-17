import Scholasticism.Aquinas.MoralVirtueComparisons

namespace Aquinas.PhilosophyInPovertyAndTheEndOfPrudence

/-- I-II.66.3 co. The good considered in itself and the good meeting
someone's immediate need give different answers even to one comparison. -/
theorem the_preference_of_philosophy_and_the_need_for_resources_can_run_in_opposite_directions :
    ∃ (worth relief : Bool → Nat), worth false < worth true ∧ relief true < relief false :=
  ⟨(fun philosophy => if philosophy then 2 else 1),
    (fun philosophy => if philosophy then 1 else 2), by decide⟩

/-- I-II.66.3 s.c. and co. Distinct faculties account for the two orders.
The first apprehends a universal object, while appetite moves the powers
to exercise. Each explanatory premise is made explicit. -/
theorem the_object_of_reason_and_the_motion_of_appetite_support_two_orderings
    {H : Type} (universal particulars moves : H → Prop)
    (higher mobilises nobler applies : H → H → Prop) (intellectual moral : H)
    (grasps : universal intellectual) (inclines : particulars moral) (agent : moves moral)
    (byObject : ∀ x y, universal x → particulars y → higher x y)
    (byAct : ∀ x y, moves x → universal y → mobilises x y)
    (species : ∀ x y, higher x y → nobler x y)
    (exercise : ∀ x y, mobilises x y → applies x y) :
    nobler intellectual moral ∧ applies moral intellectual :=
  MoralVirtueComparisons.dignity_and_motivation_give_different_comparisons
    higher mobilises nobler applies intellectual moral (byObject _ _ grasps inclines)
    (byAct _ _ agent grasps) species exercise

/-- I-II.66.3 arg. 1 and ad 1. The persistence of acquired habits under
ordinary exercise can reverse the comparison of the stability of their
objects. The two relations are indexed by the same intellectual/moral pair. -/
theorem greater_persistence_of_a_practised_habit_does_not_imply_greater_permanence_of_its_object :
    ∃ (persistence stability : Bool → Nat), persistence false < persistence true ∧
      stability true < stability false ∧
      ¬ (∀ x y, persistence x < persistence y → stability x < stability y) := by
  let habits : Bool → Nat := fun moral => if moral then 2 else 1
  let objects : Bool → Nat := fun moral => if moral then 1 else 2
  have observed : habits false < habits true := (by decide : (1 : Nat) < 2)
  have varied : objects true < objects false := (by decide : (1 : Nat) < 2)
  exact ⟨habits,objects,observed,varied,fun h => Nat.lt_asymm varied (h false true observed)⟩

/-- I-II.66.3 arg. 2, co. and ad 2. A scholar can possess the capacity for
truth without exercising it; this explains why truthful cognition as a
capacity alone does not ensure the goodness of someone's use of intellect. -/
theorem the_capacity_for_truth_can_be_present_without_the_good_use_that_qualifies_the_agent
    {P : Type} (science able willing uses goodUse : P → Prop) (p : P)
    (learned : science p) (capacity : ∀ a, science a → able a)
    (moves : ∀ a, uses a → willing a) (idle : ¬ willing p) (actual : ∀ a, goodUse a → uses a) :
    able p ∧ ¬ goodUse p := by
  have result := MoralIntellectualVirtues.speculative_virtue_supplies_capacity_for_truth
    science able willing uses p learned capacity moves idle
  exact ⟨result.1,fun h => result.2 (actual p h)⟩

/-- I-II.66.3 arg. 3 and ad 3. Moral appetite tends to the due end, but
right reason fixes the mean which determines what that end is in the matter.
Reason's direction therefore extends even to the specification of the end. -/
theorem the_prudent_standard_of_the_mean_also_specifies_the_end_intended_in_each_matter
    {M E : Type} (mean intended : M → E) (sets : M → E → Prop)
    (determines : ∀ m, sets m (mean m)) (dueEnd : ∀ m, intended m = mean m) :
    ∀ m, sets m (intended m) := by
  intro m
  rw [dueEnd m]
  exact determines m

/-- I-II.66.3 ad 1. If contemplating truth begins beatitude already, it
has the character of an end even in a case where an urgent practical good
has a greater immediate usefulness. -/
theorem a_good_that_begins_beatitude_can_be_valued_as_an_end_in_a_time_of_need
    {G : Type} (begins desiredForItself : G → Prop) (usefulness : G → Nat)
    (truth provision : G) (beatitude : begins truth)
    (final : ∀ g, begins g → desiredForItself g) (need : usefulness truth < usefulness provision) :
    desiredForItself truth ∧ usefulness truth < usefulness provision := ⟨final truth beatitude,need⟩

end Aquinas.PhilosophyInPovertyAndTheEndOfPrudence
