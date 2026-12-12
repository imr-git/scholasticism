import Scholasticism.Aquinas.MoralVirtue
import Scholasticism.Aquinas.TheGoodnessOfTheMosaicLawAndTheOfficeOfItsMessengers
import Scholasticism.Aquinas.TheHabitOfFortitudeAndItsProperMatterDisputed
import Scholasticism.Aquinas.SobrietyAndReason

namespace Aquinas.TheStrengthOfSinAndPowerInWeakness

/-- The division into good and defective is restricted to complete proper works.
A habit qualifies its possessor by disposing the person to these works. -/
theorem the_due_perfection_of_a_rational_power_makes_its_proper_works_good
    {A : Type} (proper full defective evil good : A → Prop)
    (perfects : ∀ a, proper a → full a)
    (integrity : ∀ a, full a → ¬ defective a) (privation : ∀ a, evil a → defective a)
    (division : ∀ a, proper a → good a ∨ evil a) :
    (∀ a, proper a → good a) ∧ ¬ (∃ a, proper a ∧ evil a) := by
  have excludes := fun a (h : proper a) => MoralVirtue.evil_cannot_be_the_perfection_of_power
    full defective evil a (perfects a h) integrity privation
  exact ⟨fun a h => (division a h).resolve_right (excludes a h),fun ⟨a,h,bad⟩ => excludes a h bad⟩

/-- Completion relative to a thief's proximate aim can coexist with injustice.
The qualification in the epithet does not transfer to the whole act. -/
theorem reaching_a_thiefs_proximate_end_can_leave_the_rational_measure_unsatisfied :
    let reaches := fun s : Bool × Bool => s.1 = true
    let just := fun s : Bool × Bool => s.2 = true
    let good := fun s : Bool × Bool => reaches s ∧ just s
    (reaches (true,false) ∧ ¬ good (true,false)) ∧
    (good (true,true) ∧ ¬ (∀ s, reaches s → good s)) := by
  exact ⟨⟨rfl,fun h => (by decide : false ≠ true) h.2⟩,
    ⟨⟨rfl,rfl⟩,fun h => (by decide : false ≠ true) (h (true,false) rfl).2⟩⟩

/-- Paul's use of the law as the strength of sin admits a per accidens account.
The source of the transgression and the command whose violation aggravates it
are distinguishable. An upright command can occupy this latter role. -/
theorem the_good_command_can_aggravate_the_breach_while_sin_is_the_source_of_transgression
    {X : Type} (sin law : X) (occasion : X → X → Prop) (forbids causes aggravates upright : X → Prop)
    (taking : occasion sin law) (command : forbids law)
    (gravity : ∀ x, forbids x → aggravates x) (cause : causes sin ∧ ¬ causes law)
    (good : upright law) :
    (∃ x, upright x ∧ occasion sin x ∧ aggravates x ∧ ¬ causes x) ∧ sin ≠ law := by
  obtain ⟨⟨source,aggravated,indirect⟩,distinct⟩ :=
    TheGoodnessOfTheMosaicLawAndTheOfficeOfItsMessengers.sin_taking_occasion_from_a_prohibition_can_explain_increased_guilt_without_assigning_the_efficient_cause_of_sin_to_the_command
      sin law occasion forbids causes aggravates taking command gravity cause
  exact ⟨⟨law,good,source,aggravated,indirect⟩,distinct⟩

/-- A model of the distinction between ordinary wrong and knowingly breaking a
command: the aggravating term vanishes for a person who obeys that very command. -/
theorem adding_a_prohibition_can_aggravate_a_wrong_without_making_its_observance_a_wrong :
    let gravity := fun (known disobeys : Bool) =>
      if disobeys then (if known then 2 else 1) else (0 : Nat)
    gravity false true < gravity true true ∧ gravity true false = 0 ∧
    ¬ (∀ choice, gravity false choice < gravity true choice) := by
  exact ⟨by decide,rfl,fun h => (Nat.lt_irrefl 0) (h false)⟩

/-- Isaiah's rebuke addresses strength in an inferior power. A judge can retain
that capacity in excess while the exercise violates the measure of reason and
the office provides a particular reason to preserve clarity. -/
theorem the_drinkers_bodily_capacity_does_not_supply_the_rational_virtue_required_of_a_judge
    {P : Type} (capable ordered humanVirtue judges clarity duty : P → Prop)
    (judge : P) (strength : capable judge) (disorder : ¬ ordered judge)
    (measure : ∀ p, humanVirtue p → ordered p) (office : judges judge)
    (needs : ∀ p, judges p → clarity p) (sobriety : ∀ p, clarity p → duty p) :
    duty judge ∧ (capable judge ∧ ¬ humanVirtue judge) ∧ ¬ (∀ p, capable p → humanVirtue p) := by
  have reason := SobrietyAndReason.an_office_requiring_clear_judgment_gives_a_distinct_reason_for_sobriety
    judges clarity duty judge office needs sobriety
  have fails := fun h => disorder (measure judge h)
  exact ⟨reason,⟨strength,fails⟩,fun h => fails (h judge strength)⟩

/-- Paul's endurance supplies a witness to the compatibility of weakness and
strength in different respects. A second patient can suffer an equal bodily
obstacle without that endurance: the obstacle alone does not certify strength. -/
theorem the_same_bodily_infirmity_can_be_borne_with_or_without_firmness_of_mind
    {P : Type} (weak strong : P → Prop) (paul other : P)
    (frailty : weak paul) (endures : strong paul) (same : weak other) (fails : ¬ strong other) :
    ¬ (∀ p, weak p → ¬ strong p) ∧ ¬ (∀ p, weak p → strong p) ∧ paul ≠ other :=
  ⟨TheHabitOfFortitudeAndItsProperMatterDisputed.paul_can_describe_bodily_weakness_in_someone_who_endures_it_with_strength_of_mind
    weak strong paul frailty endures,fun all => fails (all other same),fun eq => fails (eq ▸ endures)⟩

/-- An obstacle overcome gives a lower bound on the power shown, not necessarily
its precise extent. Enduring a greater obstacle is stronger evidence in this sense. -/
theorem enduring_a_greater_difficulty_rules_out_capacities_still_open_after_the_lesser
    (less greater strength : Nat) (strict : less < greater) (endures : greater ≤ strength) :
    less ≤ strength ∧ ¬ strength = less ∧
    (∃ candidate, less ≤ candidate ∧ ¬ greater ≤ candidate) := by
  exact ⟨Nat.le_trans (Nat.le_of_lt strict) endures,
    fun eq => (Nat.not_le_of_lt strict) (eq ▸ endures),
    ⟨less,Nat.le_refl _,Nat.not_le_of_lt strict⟩⟩

/-- In the occasional reading of 2 Corinthians, practice is an intermediate
cause. Two responses to the same occasion leave different levels of exercise. -/
theorem an_occasion_for_practising_endurance_need_not_by_itself_produce_increased_practice
    (prior : Nat) :
    let count := fun (occasion responds : Bool) => if occasion && responds then prior + 1 else prior
    count true true > prior ∧ count true false = prior ∧
    ¬ (∀ responds, count true responds > prior) := by
  exact ⟨Nat.lt_succ_self _,rfl,fun h => Nat.lt_irrefl _ (h false)⟩

end Aquinas.TheStrengthOfSinAndPowerInWeakness
