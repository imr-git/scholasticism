import Scholasticism.Aquinas.MoralHabitGrowth

namespace Aquinas.MoralHabitLoss

/-- I-II.53.1. An incorruptible subject and absence of a contrary cause exclude accidental and direct corruption respectively. -/
theorem first_principles_resist_both_modes_of_loss
    {H : Type}
    (loss subjectLost contrary : H → Prop)
    (firstPrinciples : H)
    (modes : ∀ h, loss h → subjectLost h ∨ contrary h)
    (intellect : ¬ subjectLost firstPrinciples)
    (light : ¬ contrary firstPrinciples) :
    ¬ loss firstPrinciples := fun h => (modes firstPrinciples h).elim intellect light

/-- I-II.53.2. The adverse cause that would corrupt a habit upon overcoming it may diminish its strength before that point. -/
theorem diminution_is_on_the_way_to_loss
    {H : Type}
    (opposed weaker lost overcome : H → Prop)
    (h : H)
    (pressure : opposed h)
    (incompleteness : ¬ overcome h)
    (partialEffect : ∀ x, opposed x → ¬ overcome x → weaker x)
    (totalEffect : ∀ x, lost x → overcome x) :
    weaker h ∧ ¬ lost h := ⟨partialEffect h pressure incompleteness, fun loss => incompleteness (totalEffect h loss)⟩

/-- I-II.53.3. Disuse can let a contrary tendency grow by removing an act that previously held it in check. -/
theorem disuse_removes_a_restraint
    {H : Type}
    (disuse restraint contraryActive present decreased : H → Prop)
    (h : H)
    (idle : disuse h)
    (contrary : present h)
    (removal : ∀ x, disuse x → ¬ restraint x)
    (unobstructed : ∀ x, present x → ¬ restraint x → contraryActive x)
    (erosion : ∀ x, contraryActive x → decreased x) :
    decreased h := erosion h (unobstructed h contrary (removal h idle))

end Aquinas.MoralHabitLoss
