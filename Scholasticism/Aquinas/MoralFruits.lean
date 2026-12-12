import Scholasticism.Aquinas.MoralBeatitudes

namespace Aquinas.MoralFruits

/-- I-II.70.1. An operation proceeding from the Spirit is called fruit as a completed and congenial act of the agent. -/
theorem a_spiritual_fruit_is_an_operation_of_its_principle
    {A : Type}
    (producedBySpirit fitting delightful finalAct fruit : A → Prop)
    (a : A)
    (operation : producedBySpirit a ∧ fitting a ∧ finalAct a)
    (pleasure : ∀ x, fitting x → delightful x)
    (metaphor : ∀ x, producedBySpirit x → finalAct x → delightful x → fruit x) :
    fruit a := metaphor a operation.1 operation.2.2 (pleasure a operation.2.1)

/-- I-II.70.2. Delightful virtuous operation suffices for fruit while beatitude also requires excellence. -/
theorem beatitudes_are_fruits_though_the_converse_fails
    {A : Type}
    (fruitfulWork excellent : A → Prop)
    (ordinary : A)
    (operation : fruitfulWork ordinary)
    (degree : ¬ excellent ordinary) :
    (∀ a, fruitfulWork a ∧ excellent a → fruitfulWork a) ∧ ¬ (∀ a, fruitfulWork a → fruitfulWork a ∧ excellent a) := ⟨fun _ h => h.1, fun h => degree (h ordinary operation).2⟩

/-- I-II.70.3. The article’s two readings of fides locate it in conduct toward a neighbor and in submission to God. -/
theorem fidelity_and_faith_order_different_relations
    {A : Type}
    (keepsPledge submitsIntellect ordersNeighbor ordersToGod : A → Prop)
    (promise belief : A)
    (integrity : keepsPledge promise)
    (assent : submitsIntellect belief)
    (firstReading : ∀ x, keepsPledge x → ordersNeighbor x)
    (secondReading : ∀ x, submitsIntellect x → ordersToGod x) :
    ordersNeighbor promise ∧ ordersToGod belief := ⟨firstReading promise integrity, secondReading belief assent⟩

/-- I-II.70.4. A work ordered upward by the Spirit conflicts in its general character with one turning away toward lower goods. -/
theorem a_work_cannot_follow_both_opposed_orders_in_the_same_respect
    {A : Type}
    (spiritFruit fleshly turnsUp turnsAway : A → Prop)
    (a : A)
    (fruit : spiritFruit a)
    (direction : ∀ x, spiritFruit x → turnsUp x)
    (aversion : ∀ x, fleshly x → turnsAway x)
    (opposition : ∀ x, turnsUp x → ¬ turnsAway x) :
    ¬ fleshly a := fun h => opposition a (direction a fruit) (aversion a h)

end Aquinas.MoralFruits
