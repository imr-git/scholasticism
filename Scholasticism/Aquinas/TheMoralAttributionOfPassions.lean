import Scholasticism.Aquinas.MoralMeasuredPassion

namespace Aquinas.TheMoralAttributionOfPassions

/-- I-II.24.1 arg. 1, ad 1. Sharing the sensitive movement with an animal
does not distribute to each instance the human mode of acting under reason.
Left plain, the movement alone fails to decide its moral assessability. -/
theorem the_same_kind_of_sensitive_movement_can_differ_in_rational_government :
    ∃ (sensitive governed assessable : Bool → Prop),
      sensitive true ∧ sensitive false ∧ governed true ∧ ¬ governed false ∧
      (∀ p, assessable p ↔ sensitive p ∧ governed p) ∧ assessable true ∧ ¬ assessable false := by
  exact ⟨fun _ => True, fun human => human = true, fun human => human = true,
    trivial, trivial, rfl, Bool.noConfusion, fun _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩,
    rfl, Bool.noConfusion⟩

/-- I-II.24.1 arg. 2, co., ad 2. A power can receive a rational standard
without being the power of reason itself. Commanded bodily movement supplies
the lesser case in the article's comparison by proximity to the will. -/
theorem participation_in_a_rational_rule_does_not_require_identity_with_reason
    {Power : Type} (limb appetite reason : Power) (canReceive : Power → Prop)
    (asClose : Power → Power → Prop) (limbObeys : canReceive limb)
    (closer : asClose appetite limb) (transfer : ∀ p q, asClose p q → canReceive q → canReceive p)
    (different : appetite ≠ reason) :
    (canReceive appetite ∧ appetite ≠ reason) ∧ ¬ ∀ p, canReceive p → p = reason := by
  have receives := transfer appetite limb closer limbObeys
  exact ⟨⟨receives, different⟩, fun collapse => different (collapse appetite receives)⟩

/-- I-II.24.1 co. Distinguish a commanded movement and a movement knowingly
allowed to proceed when prevention is possible. Both can be morally assessed.
Mere occurrence supplies no evidence that it was within the agent's control. -/
theorem a_preventable_passion_left_unchecked_can_be_assessed_with_no_positive_command
    {Act : Type} (p : Act) (orders allows voluntary assessable canCheck leavesUnchecked : Act → Prop)
    (possible : canCheck p) (omission : leavesUnchecked p) (notOrdered : ¬ orders p)
    (permits : ∀ x, canCheck x → leavesUnchecked x → allows x)
    (direct : ∀ x, orders x → voluntary x) (indirect : ∀ x, allows x → voluntary x)
    (moral : ∀ x, voluntary x → assessable x) : assessable p ∧ ¬ orders p := by
  have control : orders p ∨ allows p := Or.inr (permits p possible omission)
  exact ⟨Aquinas.MoralMeasuredPassion.passions_evaluated_through_voluntariness
    orders allows voluntary assessable p control direct indirect moral, notOrdered⟩

/-- I-II.24.1 arg. 3 and ad 3. Aristotle distinguishes being afraid or
angry from the manner of fearing or being angry: praise and blame can
track the manner while the underlying kind stays fixed. -/
theorem praise_and_blame_can_distinguish_two_instances_of_the_same_passion :
    ∃ (fear measured praised blamed : Bool → Prop),
      (∀ x, fear x) ∧ (∀ x, praised x ↔ measured x) ∧
      (∀ x, blamed x ↔ ¬ measured x) ∧ praised true ∧ blamed false ∧
      ¬ (∀ x y, fear x → fear y → (praised x ↔ praised y)) := by
  let measure : Bool → Prop := fun p => p = true
  have noMeasure : ¬ measure false := Bool.noConfusion
  exact ⟨fun _ => True, measure, measure, fun p => ¬ measure p, fun _ => trivial,
    fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, noMeasure,
    fun invariant => noMeasure ((invariant true false trivial trivial).mp rfl)⟩

/-- I-II.24.1 s.c. Augustine makes the order of the underlying love the
criterion. A single named affection can occur under right and wrong loves;
its moral goodness is consequently not a function of the bare kind alone. -/
theorem augustines_criterion_tracks_the_underlying_love_within_a_single_affective_kind
    {Episode Love Kind : Type} (x y : Episode) (root : Episode → Love) (kind : Episode → Kind)
    (right : Love → Prop) (good : Episode → Prop) (criterion : ∀ e, good e ↔ right (root e))
    (same : kind x = kind y) (oneRight : right (root x)) (otherWrong : ¬ right (root y)) :
    good x ∧ ¬ good y ∧ ¬ ∃ verdict : Kind → Prop, ∀ e, good e ↔ verdict (kind e) := by
  have yes := (criterion x).mpr oneRight
  have no : ¬ good y := fun h => otherWrong ((criterion y).mp h)
  refine ⟨yes, no, ?_⟩
  rintro ⟨verdict, determines⟩
  exact no ((determines y).mpr (same ▸ (determines x).mp yes))

end Aquinas.TheMoralAttributionOfPassions
