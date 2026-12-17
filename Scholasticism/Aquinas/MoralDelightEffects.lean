import Scholasticism.Aquinas.MoralDelightCauses

namespace Aquinas.MoralDelightEffects

/-- I-II.33.1. Aquinas explains enlargement through apprehended perfection and the appetite’s welcome for the good. -/
theorem enlargement_of_heart_by_attainment
    {P : Type}
    (enjoys recognizesGood welcomes enlargedInKnowledge enlargedInAffection : P → Prop)
    (p : P)
    (attainment : ∀ x, enjoys x → recognizesGood x ∧ welcomes x)
    (magnitude : ∀ x, recognizesGood x → enlargedInKnowledge x)
    (reception : ∀ x, welcomes x → enlargedInAffection x)
    (joy : enjoys p) :
    enlargedInKnowledge p ∧ enlargedInAffection p := ⟨magnitude p (attainment p joy).1, reception p (attainment p joy).2⟩

/-- I-II.33.2. The hearer may enjoy a verse already begun and desire its still unheard continuation. -/
theorem pleasure_in_a_part_can_prompt_desire_for_the_rest
    {P G : Type}
    (enjoys has wants : P → G → Prop)
    (completes : G → G → Prop)
    (p : P)
    (first rest : G)
    (present : enjoys p first)
    (successive : completes rest first)
    (missing : ¬ has p rest)
    (completion : ∀ x g h, enjoys x g → completes h g → ¬ has x h → wants x h) :
    enjoys p first ∧ wants p rest := ⟨present, completion p first rest present successive missing⟩

/-- I-II.33.3. Pleasure taken in reasoning directs attention to its exercise and so contributes to its performance. -/
theorem proper_pleasure_supports_reason_by_attention
    {A : Type}
    (enjoys attends aided : A → Prop)
    (reasoning : A)
    (delight : enjoys reasoning)
    (attention : ∀ x, enjoys x → attends x)
    (exercise : ∀ x, attends x → aided x) :
    aided reasoning := exercise reasoning (attention reasoning delight)

/-- I-II.33.4. The agent who delights in a proper operation attends more closely and executes it more carefully. -/
theorem delight_indirectly_perfects_operation
    {P A : Type}
    (enjoys attendsCarefully performsDiligently : P → A → Prop)
    (p : P)
    (act : A)
    (pleasure : enjoys p act)
    (attention : ∀ x a, enjoys x a → attendsCarefully x a)
    (agent : ∀ x a, attendsCarefully x a → performsDiligently x a) :
    performsDiligently p act := agent p act (attention p act pleasure)

end Aquinas.MoralDelightEffects
