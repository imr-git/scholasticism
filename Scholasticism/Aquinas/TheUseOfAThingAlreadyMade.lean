import Scholasticism.Aquinas.MoralDelightCauses
import Scholasticism.Aquinas.PerceivingTheGoodAlreadyPossessed

namespace Aquinas.TheUseOfAThingAlreadyMade

/-- I-II.32.1 co. Achieving a good and recognizing oneself as having it
can have different witnesses. The act of awareness is necessary even
when the object produced is distinct from its production. -/
theorem enjoyment_of_the_finished_work_has_witnesses_for_attainment_and_awareness
    {P G A : Type} (enjoys aware : P → G → Prop) (attains perceives : P → G → A → Prop)
    (person : P) (work : G) (pleasure : enjoys person work)
    (attainment : ∀ p g, enjoys p g → ∃ a, attains p g a)
    (knowledge : ∀ p g, enjoys p g → aware p g)
    (cognition : ∀ p g, aware p g → ∃ a, perceives p g a) :
    ∃ a b, attains person work a ∧ perceives person work b := by
  obtain ⟨a,ha⟩ := attainment _ _ pleasure
  obtain ⟨b,hb⟩ := Aquinas.MoralDelightCauses.pleasure_presupposes_an_operation
    enjoys aware perceives person work pleasure knowledge cognition
  exact ⟨a,b,ha,hb⟩

/-- I-II.32.1 arg. 1, ad 1. The same thing can be known before an
observer knows that it belongs to her. Its constant identity and the
earlier awareness of it cannot account for the timing of this delight. -/
theorem seeing_the_same_good_before_and_after_news_of_ownership_leaves_its_delight_undetermined :
    ∃ (object : Bool → Nat) (knowsObject owns awareOfOwnership pleased : Bool → Prop),
      object false = object true ∧ (∀ t, knowsObject t ∧ owns t) ∧
      (∀ t, pleased t ↔ awareOfOwnership t) ∧ ¬ pleased false ∧ pleased true ∧
      ¬ ∃ f : Nat → Prop, ∀ t, pleased t ↔ f (object t) := by
  refine ⟨fun _ => 1, fun _ => True, fun _ => True, fun t => t = true, fun t => t = true,
    rfl, fun _ => ⟨trivial,trivial⟩, fun _ => Iff.rfl, by decide, rfl, ?_⟩
  rintro ⟨f,h⟩
  exact Bool.noConfusion ((h false).mpr ((h true).mp rfl))

/-- I-II.32.1 arg. 2, ad 2. A craft can terminate in a product.
The end that is made, the act of making, and the present ability to
use it should not be collapsed into one event. -/
theorem the_use_of_a_finished_product_can_be_available_after_making_has_ceased :
    ∃ makes finished canUse usingNow enjoysHaving : Bool → Prop,
      makes false ∧ ¬ finished false ∧ ¬ makes true ∧ finished true ∧
      canUse true ∧ ¬ usingNow true ∧ enjoysHaving true ∧
      ¬ (∀ t, enjoysHaving t → makes t ∨ usingNow t) := by
  refine ⟨fun t => t = false, fun t => t = true, fun t => t = true, fun _ => False,
    fun t => t = true, rfl, by decide, by decide, rfl, rfl, id, rfl, ?_⟩
  intro all
  exact (all true rfl).elim Bool.noConfusion id

/-- I-II.32.1 arg. 3, ad 3. With a finite working power, the same kind
of activity can be proportionate earlier and onerous later. Releasing
the excess can be a cause of welcome rest. -/
theorem exceeding_the_measure_of_work_can_make_its_cessation_welcome
    (measure early late : Nat) (fitting tiring welcomesRest : Nat → Prop)
    (within : early ≤ measure) (beyond : measure < late)
    (scope : ∀ n, fitting n ↔ n ≤ measure) (fatigue : ∀ n, measure < n → tiring n)
    (relief : ∀ n, tiring n → welcomesRest n) :
    fitting early ∧ ¬ fitting late ∧ tiring late ∧ welcomesRest late ∧ early ≠ late := by
  have tired := fatigue late beyond
  exact ⟨(scope _).mpr within, fun h => (Nat.not_le_of_lt beyond) ((scope _).mp h),
    tired, relief _ tired, Nat.ne_of_lt (Nat.lt_of_le_of_lt within beyond)⟩

/-- I-II.32.1 s.c. Taken together, Ethics VII and X permit the
activity to cause enjoyment and enjoyment to perfect the activity.
The directed predicates explain why this does not identify them. -/
theorem a_pleasure_that_completes_an_activity_can_follow_it_as_a_distinct_effect
    {A : Type} (working rejoicing : A) (causes perfects : A → A → Prop)
    (fromWork : causes working rejoicing) (completion : perfects rejoicing working)
    (asym : ∀ a b, causes a b → ¬ causes b a) :
    causes working rejoicing ∧ working ≠ rejoicing ∧ ¬ causes rejoicing working := by
  have h := Aquinas.PerceivingTheGoodAlreadyPossessed.an_operation_can_cause_delight_and_be_perfected_by_it_without_identity_or_reversed_causation
    working rejoicing causes perfects fromWork completion asym
  exact ⟨fromWork, h.1, h.2.2⟩

/-- Cajetan on I-II.32.1, Leonine VI p. 224. An enduring perfection may
be enjoyed now without a current making or even an earlier acquisition
by the subject's own activity. An act of present awareness remains. -/
theorem an_inherent_good_can_be_enjoyed_without_deriving_its_possession_from_the_subjects_work :
    ∃ (possesses acquiredBySelf aware rejoices : Bool → Prop),
      (∀ t, possesses t) ∧ (∀ t, rejoices t ↔ possesses t ∧ aware t) ∧
      rejoices true ∧ ¬ rejoices false ∧ (∀ t, ¬ acquiredBySelf t) := by
  refine ⟨fun _ => True, fun _ => False, fun t => t = true, fun t => t = true,
    fun _ => trivial, ?_, rfl, by decide, fun _ => id⟩
  intro t; cases t <;> decide

end Aquinas.TheUseOfAThingAlreadyMade
