import Scholasticism.Aquinas.MoralGoodWill

namespace Aquinas.MoralExterior

/-- I-II.20.1. The act considered by reason precedes willing, while its execution follows willing. -/
theorem apprehended_deed_and_executed_deed
    {A : Type}
    (prior : A → A → Prop)
    (judged chosen executed : A)
    (presented : prior judged chosen)
    (performed : prior chosen executed)
    (strict : ∀ x y, prior x y → ¬ prior y x) :
    prior judged chosen ∧ prior chosen executed ∧ judged ≠ executed := ⟨presented, performed, fun eq => strict judged chosen presented (eq ▸ performed)⟩

/-- I-II.20.2. Complete exterior goodness requires both due matter and the good intended end. -/
theorem a_good_end_does_not_repair_defective_matter
    {A : Type}
    (dueMatter intendsGood whollyGood : A → Prop)
    (a : A)
    (intention : intendsGood a)
    (matter : ¬ dueMatter a)
    (integrity : ∀ x, whollyGood x → dueMatter x ∧ intendsGood x) :
    intendsGood a ∧ ¬ whollyGood a := ⟨intention, fun h => matter (integrity a h).1⟩

/-- I-II.20.3. A pleasant medicine has a goodness of taste over and above its medicinal goodness. -/
theorem independent_goodness_beside_the_end
    {G R : Type}
    (goodUnder : G → R → Prop)
    (pleasant curative : R)
    (medicine : G)
    (taste : goodUnder medicine pleasant)
    (health : goodUnder medicine curative)
    (distinct : pleasant ≠ curative) :
    ∃ x y, x ≠ y ∧ goodUnder medicine x ∧ goodUnder medicine y := ⟨pleasant, curative, distinct, taste, health⟩

/-- I-II.20.4. A perfect readiness thwarted solely by impossibility incurs no diminution on account of that omission. -/
theorem involuntary_failure_to_execute
    {A : Type}
    (ready prevented involuntaryLoss costsMerit : A → Prop)
    (a : A)
    (will : ready a)
    (obstacle : prevented a)
    (omission : ∀ x, ready x → prevented x → involuntaryLoss x)
    (imputation : ∀ x, involuntaryLoss x → ¬ costsMerit x) :
    ¬ costsMerit a := imputation a (omission a will obstacle)

/-- I-II.20.5. Unforeseen consequences aggravate or improve a deed through its ordinary tendency; an accidental rarity lacks that basis. -/
theorem foreseen_regular_and_accidental_outcomes
    {E : Type}
    (affects foreseen regular accidental : E → Prop)
    (e : E)
    (relevance : ∀ x, affects x → foreseen x ∨ regular x)
    (unusual : ∀ x, accidental x → ¬ regular x)
    (surprise : ¬ foreseen e)
    (chance : accidental e) :
    ¬ affects e := fun h => (relevance e h).elim surprise (unusual e chance)

/-- I-II.20.6. One continuous walk can include morally distinct phases when the walker changes purpose. -/
theorem natural_and_moral_unity
    {Phase Motion Moral : Type}
    (physical : Phase → Motion)
    (kind : Phase → Moral)
    (early late : Phase)
    (walk : Motion)
    (good bad : Moral)
    (continuity : physical early = walk ∧ physical late = walk)
    (changed : kind early = good ∧ kind late = bad)
    (opposed : good ≠ bad) :
    physical early = physical late ∧ kind early ≠ kind late := ⟨continuity.1.trans continuity.2.symm, fun eq => opposed (changed.1.symm.trans (eq.trans changed.2))⟩

end Aquinas.MoralExterior
