import Scholasticism.Aquinas.MoralDelightEffects

namespace Aquinas.MoralDelightValue

/-- I-II.34.1. An appetite can come to rest in an operation conformed to reason, furnishing a morally good delight. -/
theorem good_delight_in_a_virtuous_operation
    {A G : Type}
    (restsIn : A → G → Prop)
    (conforms : G → Prop)
    (morallyGood : A → Prop)
    (a : A)
    (virtue : G)
    (operation : restsIn a virtue)
    (right : conforms virtue)
    (order : ∀ x g, restsIn x g → conforms g → morallyGood x) :
    ∃ x, morallyGood x := ⟨a, order a virtue operation right⟩

/-- I-II.34.2. Pleasure in what only appears fitting falls outside the class of pleasures good without qualification. -/
theorem apparent_good_does_not_ensure_unqualified_goodness
    {A G : Type}
    (restsIn : A → G → Prop)
    (seemsFitting fitting : G → Prop)
    (whollyGood : A → Prop)
    (a : A)
    (g : G)
    (takenGood : seemsFitting g)
    (illusion : ¬ fitting g)
    (repose : restsIn a g)
    (criterion : ∀ x y, whollyGood x → restsIn x y → fitting y) :
    seemsFitting g ∧ ¬ whollyGood a := ⟨takenGood, fun h => illusion (criterion a g h repose)⟩

/-- I-II.34.3. Contemplation according to knowledge already acquired yields delight without acquiring knowledge anew. -/
theorem delight_in_attained_knowledge_is_no_generation
    {A : Type}
    (contemplating alreadyKnown delight learning : A → Prop)
    (a : A)
    (act : contemplating a)
    (possession : alreadyKnown a)
    (joy : ∀ x, contemplating x → delight x)
    (acquisition : ∀ x, learning x → ¬ alreadyKnown x) :
    ¬ (∀ x, delight x → learning x) := fun allLearn => acquisition a (allLearn a (joy a act)) possession

/-- I-II.34.4. A good and a bad person can both enjoy food, so that pleasure alone cannot identify moral goodness. -/
theorem sensible_pleasure_does_not_discriminate_virtue
    {P : Type}
    (enjoysFood virtuous : P → Prop)
    (good bad : P)
    (shared : enjoysFood good ∧ enjoysFood bad)
    (moral : virtuous good ∧ ¬ virtuous bad) :
    enjoysFood good ∧ virtuous good ∧ ¬ (∀ x, enjoysFood x → virtuous x) := ⟨shared.1, moral.1, fun test => moral.2 (test bad shared.2)⟩

end Aquinas.MoralDelightValue
