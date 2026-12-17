import Scholasticism.Aquinas.MoralIgnorance

namespace Aquinas.UnforeseenLossAndTheGroundOfItsImputation

/-- I-II.73.8 co. Aquinas admits imputation for a neglected risk in an illicit undertaking while distinguishing an unforeseeable accident. I-II.76.2 gives the conditions on negligent ignorance. -/
theorem two_unforeseen_effects_can_differ_in_imputability_because_only_one_risk_was_negligently_overlooked
    {A : Type} (invincible canLearn duty negligent : A → Prop)
    (foreseen illicit chargedThroughNeglect : A → Prop) (accident omitted : A)
    (unseen : ¬ foreseen accident ∧ ¬ foreseen omitted)
    (unexpected : invincible accident)
    (limit : ∀ a, invincible a → ¬ canLearn a)
    (responsible : ∀ a, negligent a → duty a ∧ canLearn a)
    (missed : illicit omitted ∧ negligent omitted)
    (criterion : ∀ a, chargedThroughNeglect a ↔ illicit a ∧ negligent a) :
    (¬ foreseen accident ∧ ¬ chargedThroughNeglect accident) ∧
    (¬ foreseen omitted ∧ chargedThroughNeglect omitted) ∧
    ¬ (∀ a, ¬ foreseen a → ¬ chargedThroughNeglect a) := by
  have free := MoralIgnorance.invincible_ignorance_is_not_negligence
    invincible canLearn duty negligent accident unexpected limit responsible
  have charged := (criterion omitted).2 missed
  exact ⟨⟨unseen.1, fun h => free ((criterion accident).1 h).2⟩,
    ⟨unseen.2, charged⟩, fun all => all omitted unseen.2 charged⟩

/-- I-II.73.8 co. A person who has never heard of a prospective penalty can incur different liabilities according to the wrong. A further fault of knowingly disregarding the penalty requires knowledge. -/
theorem a_penalty_can_follow_the_gravity_of_a_fault_even_where_contempt_for_the_penalty_is_absent
    {A : Type} (knows disregards : A → Prop) (gravity penalty : A → Nat) (theft graver : A)
    (unaware : ¬ knows theft ∧ ¬ knows graver)
    (intentional : ∀ a, disregards a → knows a)
    (order : gravity theft < gravity graver)
    (schedule : ∀ a b, gravity a < gravity b → penalty a < penalty b) :
    (penalty theft < penalty graver ∧ ¬ disregards theft ∧ ¬ disregards graver) ∧
    ¬ (∀ a b, penalty a < penalty b → disregards b) := by
  have assessed := schedule theft graver order
  have noContempt : ¬ disregards graver := fun h => unaware.2 (intentional graver h)
  exact ⟨⟨assessed, fun h => unaware.1 (intentional theft h), noContempt⟩,
    fun all => noContempt (all theft graver assessed)⟩

end Aquinas.UnforeseenLossAndTheGroundOfItsImputation
