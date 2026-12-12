import Scholasticism.Aquinas.MoralCircumstances

namespace Aquinas.TheSevenAndEightCircumstances

open Aquinas.MoralCircumstances

/-- The seven headings in the mnemonic Aquinas associates with Cicero. -/
inductive Heading where
  | who | what | whereAt | instruments | why | manner | whenAt
  deriving DecidableEq

def heading : Circumstance → Heading
  | .who => .who
  | .result | .aboutWhat => .what
  | .whereAt => .whereAt
  | .instruments => .instruments
  | .why => .why
  | .manner => .manner
  | .whenAt => .whenAt

def representative : Heading → Circumstance
  | .who => .who
  | .what => .result
  | .whereAt => .whereAt
  | .instruments => .instruments
  | .why => .why
  | .manner => .manner
  | .whenAt => .whenAt

/-- I–II.7.3 s.c. and co. All seven headings occur. Only the question
    about the patient adds an eighth circumstance to a single representative per heading. -/
theorem every_rhetorical_heading_has_a_representative_and_only_the_patient_adds_a_case :
    (∀ h, heading (representative h) = h) ∧
    (∀ c, representative (heading c) ≠ c ↔ c = .aboutWhat) ∧
    (∀ c, heading c = .what ↔ c = .aboutWhat ∨ c = .result) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h <;> rfl
  · intro c; cases c <;> simp [representative, heading]
  · intro c; cases c <;> simp [heading]

/-- I–II.7.3 arg. 1 and ad 1. Manner qualifies the act immediately
    and supplies a third case besides its two extrinsic measures. -/
theorem the_acts_manner_defeats_restriction_to_its_two_measures :
    bearing .manner = .action ∧
    ¬ (∀ c, bearing c = .action → c = .whereAt ∨ c = .whenAt) := by
  have manner := ((effect_or_action .manner).2).2 (Or.inr (Or.inl rfl))
  refine ⟨manner, ?_⟩
  intro all
  rcases all .manner manner with h | h <;> cases h

/-- I–II.7.3 arg. 2 and ad 2. Two equally rapid walks may be differently assessed once the other circumstances enter the judgment. -/
theorem a_particular_manner_of_performance_does_not_alone_determine_its_moral_assessment {Act Measure : Type}
    (firstWalk secondWalk : Act)
    (speed : Act → Measure)
    (good : Act → Prop)
    (samePace : speed firstWalk = speed secondWalk)
    (well : good firstWalk)
    (badly : ¬ good secondWalk) :
    ¬ (∀ a b, speed a = speed b → (good a ↔ good b)) := by
  intro sufficient
  exact badly ((sufficient firstWalk secondWalk samePace).mp well)

/-- I–II.7.3 arg. 3 and ad 3. Every theft requires alien property, yet instances may involve different amounts. The latter is accidental relative to this species. -/
theorem being_anothers_property_and_the_amount_taken_have_different_roles_in_theft {Act : Type}
    (small large : Act)
    (theft alien highValue : Act → Prop)
    (instances : theft small ∧ theft large)
    (essence : ∀ a, theft a → alien a)
    (lesser : ¬ highValue small)
    (greater : highValue large) :
    (alien small ∧ alien large) ∧ ¬ (∀ a, theft a → highValue a) ∧ ¬ (∀ a, theft a → ¬ highValue a) := by
  exact ⟨⟨essence small instances.1, essence large instances.2⟩,
    fun all => lesser (all small instances.1), fun all => all large instances.2 greater⟩

/-- I–II.7.3 ad 3. Cleansing enters the description of washing. Warming or cooling can distinguish two such acts. -/
theorem two_washings_can_share_the_immediate_effect_while_their_incidental_effects_differ {Act : Type}
    (warm cool : Act)
    (washes cleans warms : Act → Prop)
    (casesOfWashing : washes warm ∧ washes cool)
    (effectRule : ∀ a, washes a → cleans a)
    (extra : warms warm)
    (other : ¬ warms cool) :
    (cleans warm ∧ warms warm) ∧ (cleans cool ∧ ¬ warms cool) ∧ ¬ (∀ a, cleans a → warms a) := by
  have c := effectRule cool casesOfWashing.2
  exact ⟨⟨effectRule warm casesOfWashing.1, extra⟩, ⟨c, other⟩, fun all => other (all cool c)⟩

/-- I–II.7.3 ad 3. Vary the further purpose while preserving the end by which the action counts as courageous. -/
theorem the_good_of_fortitude_can_specify_an_act_while_civic_deliverance_is_a_further_end {Act : Type}
    (defence endurance : Act)
    (courageous forFortitude forCity : Act → Prop)
    (both : courageous defence ∧ courageous endurance)
    (formalEnd : ∀ a, courageous a → forFortitude a)
    (civic : forCity defence)
    (otherEnd : ¬ forCity endurance) :
    (forFortitude defence ∧ forCity defence) ∧ (forFortitude endurance ∧ ¬ forCity endurance) ∧ ¬ (∀ a, courageous a → forCity a) := by
  exact ⟨⟨formalEnd defence both.1, civic⟩, ⟨formalEnd endurance both.2, otherEnd⟩,
    fun all => otherEnd (all endurance both.2)⟩

end Aquinas.TheSevenAndEightCircumstances
