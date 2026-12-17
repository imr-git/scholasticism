import Scholasticism.Aquinas.MoralFearObjects

namespace Aquinas.TheFearOneCanAnticipate

/-- The relation specifies the object of each of two fears. Its second
step leads to the danger itself. There is no loop at any of the three. -/
inductive Object where | anticipation | alarm | danger
  deriving DecidableEq

def shrinksFrom (a b : Object) : Prop :=
  (a = .anticipation ∧ b = .alarm) ∨ (a = .alarm ∧ b = .danger)

theorem fearing_a_fear_can_give_two_different_objects_without_any_act_fleeing_itself :
    shrinksFrom .anticipation .alarm ∧ shrinksFrom .alarm .danger ∧
    (∀ x, ¬ shrinksFrom x x) ∧ ¬ shrinksFrom .anticipation .danger := by
  refine ⟨Or.inl ⟨rfl,rfl⟩, Or.inr ⟨rfl,rfl⟩, ?_, ?_⟩
  · intro x
    cases x <;> simp [shrinksFrom]
  · simp [shrinksFrom]

/-- The first fear can move a person to take care. Two possible histories
agree on its occurrence and disagree on that of the fear it anticipates. -/
theorem care_prompted_by_one_fear_can_prevent_another_while_leaving_the_first_fear_real :
    ∃ anticipates takesCare laterAlarm : Bool → Prop,
      (∀ h, anticipates h) ∧ (∀ h, takesCare h → ¬ laterAlarm h) ∧
      (takesCare true ∧ ¬ laterAlarm true) ∧ (¬ takesCare false ∧ laterAlarm false) := by
  refine ⟨fun _ => True, fun h => h = true, fun h => h = false, fun _ => trivial,
    ?_, ⟨rfl,by decide⟩, ⟨by decide,rfl⟩⟩
  intro history care alarm
  exact Bool.noConfusion (care.symm.trans alarm)

/-- Present possession of one fear does not settle the time of its object.
The anticipated fear can be wholly absent at the time of the first act. -/
theorem the_present_act_can_anticipate_an_episode_that_has_yet_to_begin
    {F : Type} (first later : F) (begins : F → Nat) (anticipates : F → F → Prop)
    (expectation : anticipates first later) (order : begins first < begins later) :
    anticipates first later ∧ first ≠ later ∧ ¬ begins later ≤ begins first ∧
    ¬ (∀ x y, anticipates x y → begins y ≤ begins x) := by
  have future := Nat.not_le_of_gt order
  exact ⟨expectation, fun eq => Nat.lt_irrefl _ (eq ▸ order), future, fun all => future (all first later expectation)⟩

/-- Augustine's exclusion concerns what is under voluntary government.
Aquinas also considers the approach of an occasion that would make fear
necessary. The universal exclusion would erase that distinction. -/
theorem voluntary_government_can_exclude_one_description_without_excluding_an_externally_imposed_fear
    {E : Type} (resolved impending : E) (underWill uncontrolled requiresResistance feared : E → Prop)
    (choice : underWill resolved) (selfRule : ∀ e, underWill e → ¬ feared e)
    (danger : uncontrolled impending) (necessity : ∀ e, uncontrolled e → requiresResistance e)
    (appraisal : ∀ e, requiresResistance e → feared e) :
    (underWill resolved ∧ ¬ feared resolved) ∧
    (∃ e, uncontrolled e ∧ feared e ∧ e ≠ resolved) ∧ ¬ (∀ e, ¬ feared e) := by
  obtain ⟨e,ext,afraid⟩ := MoralFearObjects.fear_can_itself_be_feared_under_exterior_aspect
    uncontrolled requiresResistance feared impending danger necessity appraisal
  have settled := selfRule resolved choice
  exact ⟨⟨choice,settled⟩, ⟨e,ext,afraid,fun eq => settled (eq ▸ afraid)⟩, fun all => all e afraid⟩

/-- Loving one's love and grieving over grief show why the analogy is
plausible. A premise extending that possibility to fear is substantive. -/
inductive Passion where | love | grief | fear
  deriving DecidableEq

theorem the_examples_of_love_and_grief_leave_the_analogy_to_fear_in_need_of_a_premise :
    ∃ accepts rejects : Passion → Prop,
      (accepts .love ∧ accepts .grief ∧ accepts .fear) ∧
      (rejects .love ∧ rejects .grief ∧ ¬ rejects .fear) := by
  exact ⟨fun _ => True,fun p => p ≠ .fear,⟨trivial,trivial,trivial⟩,⟨by decide,by decide,fun n => n rfl⟩⟩

end Aquinas.TheFearOneCanAnticipate
