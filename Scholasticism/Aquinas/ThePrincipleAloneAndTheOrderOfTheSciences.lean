import Scholasticism.Aquinas.MoralIntellectualVirtues
import Scholasticism.Aquinas.WillingTheGoodAndItsMeans

namespace Aquinas.ThePrincipleAloneAndTheOrderOfTheSciences

/-- First divide by how truth is known. Only the mediated branch divides
again by whether the resolution is local to a field or reaches first causes. -/
inductive Access (Field : Type) where
  | immediate
  | inField (field : Field)
  | highest
  deriving DecidableEq

inductive Habit (Field : Type) where
  | understanding
  | science (field : Field)
  | wisdom
  deriving DecidableEq

def perfects {F : Type} : Access F → Habit F
  | .immediate => .understanding
  | .inField field => .science field
  | .highest => .wisdom

theorem many_sciences_can_be_distinguished_by_field_while_the_highest_resolution_has_one_office
    {F : Type} (left right : F) (different : left ≠ right) :
    perfects (.inField left) ≠ perfects (.inField right) ∧
    (∀ a : Access F, perfects a = .wisdom ↔ a = .highest) ∧
    (∀ a : Access F, perfects a = .understanding ↔ a = .immediate) := by
  refine ⟨fun eq => different (Habit.science.inj eq),?_,?_⟩
  · intro a; cases a <;> simp [perfects]
  · intro a; cases a <;> simp [perfects]

/-- Wisdom can demonstrate and also assess the principles and conclusions
of other sciences. Common demonstrative procedure does not put every special
science in a position to assess the principles of every other one. -/
theorem a_demonstrative_science_of_first_causes_can_judge_what_a_special_science_presupposes
    {H : Type} (highest resolves judgesAll demonstrates : H → Prop) (wisdom localStudy : H)
    (first : highest wisdom) (order : ∀ h, highest h → resolves h)
    (judges : ∀ h, resolves h → judgesAll h)
    (common : demonstrates wisdom ∧ demonstrates localStudy) (limited : ¬ judgesAll localStudy) :
    (demonstrates wisdom ∧ judgesAll wisdom) ∧ wisdom ≠ localStudy ∧
    ¬ (∀ h, demonstrates h → judgesAll h) := by
  have scope := MoralIntellectualVirtues.wisdom_judges_by_highest_causes highest resolves judgesAll wisdom first order judges
  exact ⟨⟨common.1,scope⟩,fun eq => limited (eq ▸ scope),fun all => limited (all localStudy common.2)⟩

/-- The starting point can be grasped in its own right before the inference.
In using it to demonstrate, the knower grasps both the ground and the result. -/
theorem a_ground_grasped_on_its_own_can_be_the_same_ground_used_with_a_conclusion_in_science
    {A O : Type} (simple proofAct : A) (principle result : O)
    (grasps : A → O → Prop) (because : A → O → O → Prop)
    (known : grasps simple principle) (stillOpen : ¬ grasps simple result)
    (inference : because proofAct result principle)
    (rule : ∀ a x y, because a x y → grasps a x ∧ grasps a y) :
    (grasps simple principle ∧ ¬ grasps simple result) ∧
    (grasps proofAct principle ∧ grasps proofAct result) ∧ simple ≠ proofAct ∧
    ¬ (∀ a, grasps a principle → grasps a result) := by
  obtain ⟨_,acts,ground,conclusion,noConverse⟩ :=
    WillingTheGoodAndItsMeans.an_assent_to_a_conclusion_can_include_its_principle_although_the_principle_can_be_grasped_alone
      simple proofAct principle result grasps because known stillOpen inference rule
  exact ⟨⟨known,stillOpen⟩,⟨ground,conclusion⟩,acts,noConverse⟩

/-- Unlike the color/illumination comparison under a single act, attending
to a principle does not always bring the conclusion into consideration. -/
theorem joint_vision_of_color_and_light_does_not_force_joint_attention_to_a_principle_and_its_conclusion
    {A : Type} (seesColor seesLight graspsGround seesResult : A → Prop) (lit alone : A)
    (color : seesColor lit) (illumination : ∀ a, seesColor a → seesLight a)
    (ground : graspsGround alone) (noResult : ¬ seesResult alone) :
    (seesColor lit ∧ seesLight lit) ∧
    ¬ (∀ a, graspsGround a → seesResult a) :=
  ⟨⟨color,illumination _ color⟩,fun h => noResult (h alone ground)⟩

/-- Apparent priority to a learner may reverse explanatory priority.  The
inequalities represent only these two orders, without assuming any measured
degree of knowability in Aristotle. -/
theorem a_cause_can_be_learned_later_than_its_effect_although_it_is_prior_in_explanation
    {O : Type} (learn explain : O → Nat) (cause effect : O)
    (later : learn effect < learn cause) (prior : explain cause < explain effect) :
    cause ≠ effect ∧ ¬ (∀ x y, learn x < learn y → explain x < explain y) := by
  exact ⟨fun eq => (Nat.lt_irrefl _) (eq ▸ prior),fun all => Nat.lt_asymm prior (all effect cause later)⟩

/-- An inference may conserve truth when both premises are true while a
premise admitted as plausible is false. Take the same implication p → p
in two cases, with the admitted proposition true in one and false in the
other. Valid form does not guarantee the truth of every dialectical assent. -/
theorem the_same_valid_syllogistic_step_can_carry_a_true_or_a_false_dialectical_premise :
    let admits : Bool → Bool := fun _ => true
    let premiseTrue := fun case_ : Bool => case_ = true
    let conclusionTrue := fun case_ : Bool => case_ = true
    (∀ case_, premiseTrue case_ → conclusionTrue case_) ∧
    (admits true = true ∧ premiseTrue true ∧ conclusionTrue true) ∧
    (admits false = true ∧ ¬ premiseTrue false ∧ ¬ conclusionTrue false) ∧
    ¬ (∀ case_, admits case_ = true → conclusionTrue case_) := by
  exact ⟨fun _ h => h,⟨rfl,rfl,rfl⟩,⟨rfl,by decide,by decide⟩,
    fun all => (by decide : false ≠ true) (all false rfl)⟩

end Aquinas.ThePrincipleAloneAndTheOrderOfTheSciences
