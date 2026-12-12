import Scholasticism.Aquinas.MoralHope

namespace Aquinas.MoralFear

/-- I-II.41.1. Fear involves sensitive appetite and organic contraction, fulfilling the stricter description of passion. -/
theorem fear_is_an_organic_appetitive_passion
    {A : Type}
    (fear sensitive contracts affectsBody properPassion : A → Prop)
    (a : A)
    (movement : ∀ x, fear x → sensitive x ∧ contracts x)
    (organic : ∀ x, contracts x → affectsBody x)
    (account : ∀ x, sensitive x → affectsBody x → properPassion x)
    (h : fear a) :
    properPassion a := account a (movement a h).1 (organic a (movement a h).2)

/-- I-II.41.2. Fear and hope both require a future arduous object but concern it under opposed valuations. -/
theorem fear_and_hope_distinguished_by_object
    {A G : Type}
    (object : A → G)
    (apprehendedGood apprehendedEvil : G → Prop)
    (fear hope : A)
    (evil : apprehendedEvil (object fear))
    (good : apprehendedGood (object hope))
    (contraries : ∀ g, apprehendedGood g → ¬ apprehendedEvil g) :
    object fear ≠ object hope := fun eq => contraries (object hope) good (eq ▸ evil)

/-- I-II.41.3. Nature supplies the inclination to preserve existence while apprehension is required for the passion itself. -/
theorem natural_fear_still_requires_apprehension
    {E : Type}
    (corruptive opposedToNature feared apprehended : E → Prop)
    (danger : E)
    (injury : corruptive danger)
    (preservation : ∀ x, corruptive x → opposedToNature x)
    (cognition : ∀ x, feared x → apprehended x)
    (unseen : ¬ apprehended danger) :
    opposedToNature danger ∧ ¬ feared danger := ⟨preservation danger injury, fun h => unseen (cognition danger h)⟩

/-- I-II.41.4. Fear concerning a shameful deed can concern a prospectiveDisgrace act or the exposure of one already done. -/
theorem shame_at_what_is_done_and_fear_of_disgrace
    {A : Type}
    (prospectiveDisgrace performedDisgrace blush shame : A → Prop)
    (proposed past : A)
    (beforeAct : prospectiveDisgrace proposed)
    (afterAct : performedDisgrace past)
    (anticipated : ∀ x, prospectiveDisgrace x → blush x)
    (committed : ∀ x, performedDisgrace x → shame x)
    (timeOrder : ∀ x, performedDisgrace x → ¬ prospectiveDisgrace x) :
    blush proposed ∧ shame past ∧ proposed ≠ past := ⟨anticipated proposed beforeAct, committed past afterAct, fun eq => timeOrder past afterAct (eq ▸ beforeAct)⟩

end Aquinas.MoralFear
