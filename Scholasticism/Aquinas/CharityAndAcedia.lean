import Scholasticism.Aquinas.CharityAndHatred

namespace Aquinas.CharityAndAcedia

/-- II-II.35.1, co.. Aquinas distinguishes sorrow at a true good from sorrow with a fitting object that becomes so oppressive as to impede an otherwise good act. -/
theorem sorrow_can_fail_by_its_object_or_by_disabling_good_action
    {S : Type}
    (fittingObject blocksGood wellOrdered : S → Prop)
    (grieving : S)
    (objectOfSorrow : fittingObject grieving)
    (burden : blocksGood grieving)
    (measure : ∀ s, wellOrdered s → ¬ blocksGood s) :
    fittingObject grieving ∧ ¬ wellOrdered grieving := ⟨objectOfSorrow, fun h => measure grieving h burden⟩

/-- II-II.35.2, co.. The divine good that charity makes a matter for joy distinguishes acedia from aversion to the particular difficulties of individual virtues. -/
theorem sorrow_at_the_divine_good_has_a_distinctive_object
    {S G : Type}
    (saddens : S → G)
    (acedia discomfort : S)
    (divineGood difficulty : G)
    (objectOfAcedia : saddens acedia = divineGood)
    (burden : saddens discomfort = difficulty)
    (objects : divineGood ≠ difficulty) :
    acedia ≠ discomfort := fun h => objects (objectOfAcedia.symm.trans ((congrArg saddens h).trans burden))

/-- II-II.35.3, co.. Consent to flee a divine good is a further condition Aquinas distinguishes from an imperfect initial movement. -/
theorem the_first_movement_of_reluctance_can_lack_consent
    {A : Type}
    (reluctant consents completedRefusal : A → Prop)
    (firstMotion : A)
    (feeling : reluctant firstMotion)
    (noConsent : ¬ consents firstMotion)
    (completed : ∀ a, completedRefusal a → consents a) :
    reluctant firstMotion ∧ ¬ completedRefusal firstMotion := ⟨feeling, fun h => noConsent (completed firstMotion h)⟩

/-- II-II.35.4, co.. Aquinas’s account of capital vice asks whether one vice supplies an end pursued in another act, as when escape from sorrow motivates a later choice. -/
theorem avoidance_of_an_oppressive_sorrow_can_generate_a_further_fault
    {V A : Type}
    (causesSorrow : V → Prop)
    (seeksEscapeFrom : A → V → Prop)
    (motivates : V → A → Prop)
    (acedia : V)
    (furtherAct : A)
    (burden : causesSorrow acedia)
    (escape : seeksEscapeFrom furtherAct acedia)
    (endReason : ∀ v a, causesSorrow v → seeksEscapeFrom a v → motivates v a) :
    ∃ a, motivates acedia a := ⟨furtherAct, endReason acedia furtherAct burden escape⟩

end Aquinas.CharityAndAcedia
