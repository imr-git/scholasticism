import Scholasticism.Aquinas.MoralSorrowRemedies

namespace Aquinas.MoralSorrowValue

/-- I-II.39.1. Failure to grieve at an actual evil would require a failure either to perceive it or to reject it. -/
theorem sorrow_fitting_given_an_evil
    {E : Type}
    (recognizes rejects sorrows : E → Prop)
    (e : E)
    (awareness : recognizes e)
    (opposition : rejects e)
    (absence : ∀ x, ¬ sorrows x → ¬ recognizes x ∨ ¬ rejects x) :
    sorrows e := Classical.byContradiction (fun none => ((absence e none).elim (fun h => h awareness) (fun h => h opposition)))

/-- I-II.39.2. Correct judgment of a present evil and right rejection by the will explain a morally honorable sorrow. -/
theorem right_judgment_and_will_make_sorrow_honorable
    {A : Type}
    (rightJudgment rightRefusal honorable : A → Prop)
    (sorrow : A)
    (discernment : rightJudgment sorrow)
    (upright : rightRefusal sorrow)
    (honesty : ∀ x, rightJudgment x → rightRefusal x → honorable x) :
    ∃ x, rightJudgment x ∧ rightRefusal x ∧ honorable x := ⟨sorrow, discernment, upright, honesty sorrow discernment upright⟩

/-- I-II.39.3. Sorrow at sin has utility through a further movement to avoid the evil. -/
theorem sorrow_works_toward_repentance
    {P : Type}
    (grievesAtSin rejectsSin directedToRepentance : P → Prop)
    (p : P)
    (grief : grievesAtSin p)
    (refusal : ∀ x, grievesAtSin x → rejectsSin x)
    (amendment : ∀ x, rejectsSin x → directedToRepentance x) :
    directedToRepentance p := amendment p (refusal p grief)

/-- I-II.39.4. In each case Aquinas identifies a worse alternative, through either failure to reject actual evil or complete alienation from a good. -/
theorem sorrow_is_not_the_worst_evil
    {A : Type}
    (realEvil apparentEvil : A → Prop)
    (worse : A → A → Prop)
    (a : A)
    (division : realEvil a ∨ apparentEvil a)
    (failureToReject : ∀ x, realEvil x → ∃ y, worse y x)
    (alienation : ∀ x, apparentEvil x → ∃ y, worse y x) :
    ¬ (∀ y, ¬ worse y a) := by
  obtain ⟨y, hy⟩ := division.elim (failureToReject a) (alienation a)
  exact fun maximal => maximal y hy

end Aquinas.MoralSorrowValue
