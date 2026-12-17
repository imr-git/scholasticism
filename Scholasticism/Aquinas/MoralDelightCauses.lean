import Scholasticism.Aquinas.MoralDelight

namespace Aquinas.MoralDelightCauses

/-- I-II.32.1. Cognition of the attained good is an actual cognitive operation required for delight. -/
theorem pleasure_presupposes_an_operation
    {P G A : Type}
    (delights knowsAttained : P → G → Prop)
    (knowsThrough : P → G → A → Prop)
    (p : P)
    (g : G)
    (delight : delights p g)
    (awareness : ∀ x y, delights x y → knowsAttained x y)
    (actuality : ∀ x y, knowsAttained x y → ∃ a, knowsThrough x y a) :
    ∃ a, knowsThrough p g a := actuality p g (awareness p g delight)

/-- I-II.32.2. Where prolonged contact produces excess, removal can itself become agreeable. -/
theorem change_can_restore_due_measure
    {P G : Type}
    (excess removalRestores welcomesRemoval : P → G → Prop)
    (p : P)
    (source : G)
    (continued : excess p source)
    (measure : ∀ x y, excess x y → removalRestores x y)
    (fitting : ∀ x y, removalRestores x y → welcomesRemoval x y) :
    welcomesRemoval p source := fitting p source (measure p source continued)

/-- I-II.32.3. Presence in act, presence in power and cognitive likeness give three degrees of conjunction. -/
theorem present_possession_hope_and_memory
    {Mode : Type}
    (closer yieldsGreaterDelight : Mode → Mode → Prop)
    (actual hopeful remembered : Mode)
    (act : closer actual hopeful)
    (power : closer hopeful remembered)
    (degree : ∀ x y, closer x y → yieldsGreaterDelight x y)
    (transitive : ∀ x y z, closer x y → closer y z → closer x z) :
    yieldsGreaterDelight actual hopeful ∧ yieldsGreaterDelight hopeful remembered ∧ yieldsGreaterDelight actual remembered := ⟨degree actual hopeful act, degree hopeful remembered power, degree actual remembered (transitive actual hopeful remembered act power)⟩

/-- I-II.32.4. Remembering a danger from which one escaped presents the absence of an evil as a present good. -/
theorem remembered_sorrow_can_cause_present_delight
    {E : Type}
    (remembers escaped awareOfSafety rejoices : E → Prop)
    (e : E)
    (past : remembers e)
    (safe : escaped e)
    (recollection : ∀ x, remembers x → escaped x → awareOfSafety x)
    (good : ∀ x, awareOfSafety x → rejoices x) :
    rejoices e := good e (recollection e past safe)

/-- I-II.32.5. Another person’s praise can make someone aware of an apparent good in himself. -/
theorem praise_can_give_pleasure_through_appraisal
    {P : Type}
    (praises : P → P → Prop)
    (credible : P → Prop)
    (awareOfGood delights : P → Prop)
    (speaker hearer : P)
    (praise : praises speaker hearer)
    (trust : credible speaker)
    (witness : ∀ x y, credible x → praises x y → awareOfGood y)
    (appreciation : ∀ x, awareOfGood x → delights x) :
    delights hearer := appreciation hearer (witness speaker hearer trust praise)

/-- I-II.32.6. By affective union the good one brings about in a friend is apprehended as one’s own. -/
theorem beneficence_toward_a_friend_can_delight
    {P G : Type}
    (givesGood : P → P → G → Prop)
    (friend : P → P → Prop)
    (treatsAsOwn delightsIn : P → G → Prop)
    (giver recipient : P)
    (gift : G)
    (friendship : friend giver recipient)
    (benefit : givesGood giver recipient gift)
    (union : ∀ x y g, friend x y → givesGood x y g → treatsAsOwn x g)
    (joy : ∀ x g, treatsAsOwn x g → delightsIn x g) :
    delightsIn giver gift := joy giver gift (union giver recipient gift friendship benefit)

/-- I-II.32.7. The rival potter can be agreeable by likeness yet unwelcome insofar as competition obstructs a cherished good. -/
theorem likeness_and_competition
    {P : Type}
    (like competes agreeableAsLike obstructs unwelcomeAsRival : P → P → Prop)
    (p q : P)
    (sameCraft : like p q)
    (rivalry : competes p q)
    (unity : ∀ x y, like x y → agreeableAsLike x y)
    (trade : ∀ x y, competes x y → obstructs x y)
    (loss : ∀ x y, obstructs x y → unwelcomeAsRival x y) :
    agreeableAsLike p q ∧ unwelcomeAsRival p q := ⟨unity p q sameCraft, loss p q (trade p q rivalry)⟩

/-- I-II.32.8. Wonder at an effect with an unknown cause raises desire for knowledge that is delightful when joined to hope. -/
theorem wonder_pleases_through_hope_of_understanding
    {P : Type}
    (seesEffect knowsCause inquires hopes delights : P → Prop)
    (p : P)
    (observes : seesEffect p)
    (hidden : ¬ knowsCause p)
    (wonder : ∀ x, seesEffect x → ¬ knowsCause x → inquires x)
    (expectation : hopes p)
    (hopePleasure : ∀ x, inquires x → hopes x → delights x) :
    delights p := hopePleasure p (wonder p observes hidden) expectation

end Aquinas.MoralDelightCauses
