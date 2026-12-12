import Scholasticism.Aquinas.MoralLoveCauses

namespace Aquinas.TheRivalPotterAndTheAdmiredSinger

/-- I-II.27.3 arg. 1, s.c., co. The potters share a trade but compete
for a sale. The shared form can dispose each to goodwill even while an
obstacle to personal gain explains a hostile response. -/
theorem the_rival_potters_can_have_a_ground_of_goodwill_and_a_distinct_ground_of_quarrel
    {P Form : Type} (one other : P) (craft : Form) (has : P → Form → Prop)
    (united disposed obstructs resents : P → P → Prop)
    (potters : has one craft ∧ has other craft)
    (likeness : ∀ p q f, has p f → has q f → united p q)
    (kinship : ∀ p q, united p q → disposed p q)
    (loss : obstructs other one) (response : ∀ p q, obstructs q p → resents p q) :
    (disposed one other ∧ resents one other) ∧ ¬ (∀ p q, disposed p q → ¬ resents p q) := by
  have good := Aquinas.MoralLoveCauses.common_form_disposes_to_benevolence
    has united disposed one other craft potters likeness kinship
  have hostile := response one other loss
  exact ⟨⟨good, hostile⟩, fun incompatible => incompatible one other good hostile⟩

/-- I-II.27.3 arg. 3, ad 3. A sick patient lacks actual health while
remaining capable of it and directed to its attainment. This is the
second sense of likeness, measured by the corresponding actuality. -/
theorem lacking_health_is_compatible_with_a_real_capacity_directed_toward_health
    {P G : Type} (patient : P) (health : G) (has capable inclined : P → G → Prop)
    (ill : ¬ has patient health) (recoverable : capable patient health)
    (appetite : ∀ p g, capable p g → inclined p g) :
    (¬ has patient health ∧ inclined patient health) ∧
    ¬ (∀ p g, inclined p g → has p g) := by
  have aims := appetite patient health recoverable
  exact ⟨⟨ill, aims⟩, fun all => ill (all patient health aims)⟩

/-- I-II.27.3 arg. 2 and ad 2. The singer can esteem the writer's art
on the same proportional ground on which the singer values singing.
An identity of the two arts would be an additional condition. -/
theorem admiration_of_anothers_achievement_can_rest_on_proportion_between_distinct_arts
    {P Art : Type} (singer writer : P) (singing writing : Art) (proper : P → Art)
    (excels : P → Art → Prop) (own : proper singer = singing ∧ proper writer = writing)
    (success : excels singer singing ∧ excels writer writing) (different : singing ≠ writing) :
    (excels singer (proper singer) ∧ excels writer (proper writer)) ∧
    (proper singer ≠ proper writer ∧ singer ≠ writer) := by
  have distinct : proper singer ≠ proper writer := by simpa [own.1, own.2] using different
  exact ⟨⟨own.1 ▸ success.1, own.2 ▸ success.2⟩, distinct, fun h => distinct (congrArg proper h)⟩

/-- I-II.27.3 ad 4. Expectation of help and rational recognition of a
virtue are two sufficient grounds proposed in the reply. Either can be
present in someone who lacks the corresponding perfected habit. -/
theorem either_benefit_expected_or_rational_affinity_can_ground_esteem_before_habituation
    {P : Type} (seeker : P) (hopesForAid recognizes possesses esteems : P → Prop)
    (ground : hopesForAid seeker ∨ recognizes seeker) (stillLacks : ¬ possesses seeker)
    (utility : ∀ p, hopesForAid p → esteems p) (seeds : ∀ p, recognizes p → esteems p) :
    (esteems seeker ∧ ¬ possesses seeker) ∧ ¬ (∀ p, esteems p → possesses p) := by
  have esteem := ground.elim (utility seeker) (seeds seeker)
  exact ⟨⟨esteem, stillLacks⟩, fun all => stillLacks (all seeker esteem)⟩

/-- The common form of a trade and the good which divides its two
practitioners vary independently. This finite case witnesses the
compatibility without assuming a hostility for every pair of potters. -/
inductive Potter where
  | elder | rival | apprentice
  deriving DecidableEq

theorem one_shared_trade_can_include_both_a_rival_and_a_noncompeting_apprentice :
    let hasTrade := fun _ : Potter => True
    let competes := fun a b : Potter => a = .elder ∧ b = .rival
    (∃ a b, a ≠ b ∧ hasTrade a ∧ hasTrade b ∧ competes a b) ∧
    (∃ a b, a ≠ b ∧ hasTrade a ∧ hasTrade b ∧ ¬ competes a b) := by
  refine ⟨⟨.elder, .rival, by decide, trivial, trivial, rfl, rfl⟩, ?_⟩
  exact ⟨.elder, .apprentice, by decide, trivial, trivial, by decide⟩

end Aquinas.TheRivalPotterAndTheAdmiredSinger
