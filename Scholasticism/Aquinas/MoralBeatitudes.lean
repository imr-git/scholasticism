import Scholasticism.Aquinas.MoralGifts

namespace Aquinas.MoralBeatitudes

/-- I-II.69.1. The operation issuing from a disposition can count as blessed through the hope of the end toward which it moves. -/
theorem beatitudes_are_acts_approaching_the_end
    {A : Type}
    (operation advances groundsHope blessedInHope : A → Prop)
    (a : A)
    (exercise : operation a ∧ advances a)
    (approach : ∀ x, advances x → groundsHope x)
    (anticipation : ∀ x, groundsHope x → blessedInHope x) :
    operation a ∧ blessedInHope a := ⟨exercise.1, anticipation a (approach a exercise.2)⟩

/-- I-II.69.2. A first participation in promised happiness in the present can coexist with its consummation in the future. -/
theorem a_reward_can_begin_before_its_completion
    {R S : Type}
    (begins complete : R → S → Prop)
    (present future : S)
    (reward : R)
    (anticipation : begins reward present ∧ ¬ complete reward present)
    (fulfillment : complete reward future) :
    begins reward present ∧ complete reward future ∧ present ≠ future := ⟨anticipation.1, fulfillment, fun eq => anticipation.2 (eq ▸ fulfillment)⟩

/-- I-II.69.3. The inward and outward fruits of active life supply dispositions for contemplative beatitude. -/
theorem purity_and_peace_prepare_for_contemplation
    {A : Type}
    (inwardOrder outwardJustice pure peaceful prepared : A → Prop)
    (a : A)
    (active : inwardOrder a ∧ outwardJustice a)
    (purity : ∀ x, inwardOrder x → pure x)
    (peace : ∀ x, outwardJustice x → peaceful x)
    (contemplative : ∀ x, pure x → peaceful x → prepared x) :
    prepared a := contemplative a (purity a active.1) (peace a active.2)

/-- I-II.69.4. Making peace imitates the divine unity and disposes to the filial likeness named in the promise. -/
theorem the_peacemakers_reward_fits_imitation_of_god
    {A : Type}
    (makesPeace imitatesUnity fittingFiliation : A → Prop)
    (a : A)
    (peace : makesPeace a)
    (exemplar : ∀ x, makesPeace x → imitatesUnity x)
    (likeness : ∀ x, imitatesUnity x → fittingFiliation x) :
    fittingFiliation a := likeness a (exemplar a peace)

end Aquinas.MoralBeatitudes
