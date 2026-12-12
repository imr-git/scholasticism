import Scholasticism.Aquinas.MoralStain

namespace Aquinas.MoralPenalDebt

/-- I-II.87.1. Reason, human government and divine government supply distinct orders against which an act can offend. -/
theorem a_violated_order_accounts_for_a_corresponding_debt
    {A R : Type}
    (violates incurs : A → R → Prop)
    (a : A)
    (reason community divine : R)
    (disorders : violates a reason ∧ violates a community ∧ violates a divine)
    (orderRule : ∀ x r, violates x r → incurs x r) :
    incurs a reason ∧ incurs a community ∧ incurs a divine := ⟨orderRule a reason disorders.1, orderRule a community disorders.2.1, orderRule a divine disorders.2.2⟩

/-- I-II.87.2. The contrary-to-will character of a burden can attach to the effect of a chosen act. -/
theorem an_unwanted_effect_can_be_penal_while_the_act_is_chosen
    {A E : Type}
    (chosen : A → Prop)
    (effectOf : E → A → Prop)
    (unwanted penal : E → Prop)
    (a : A)
    (e : E)
    (choice : chosen a)
    (result : effectOf e a)
    (burden : unwanted e)
    (penalty : ∀ y x, effectOf y x → unwanted y → penal y) :
    chosen a ∧ penal e := ⟨choice, penalty e a result burden⟩

/-- I-II.87.3. Disorder that eliminates charity breaks the principle of the will’s order to God, leaving a debt not reparable from within. -/
theorem aversion_from_the_last_end_removes_the_internal_principle_of_repair
    {A : Type}
    (aversion losesCharity internallyReparable enduringDebt : A → Prop)
    (a : A)
    (fault : aversion a)
    (endAsPrinciple : ∀ x, aversion x → losesCharity x)
    (repair : ∀ x, losesCharity x → ¬ internallyReparable x)
    (debt : ∀ x, aversion x → ¬ internallyReparable x → enduringDebt x) :
    enduringDebt a := debt a fault (repair a (endAsPrinciple a fault))

/-- I-II.87.4. Aversion bears on the infinite good lost and positive conversion bears on a finite creaturely good. -/
theorem loss_and_positive_penalty_follow_different_aspects
    {A : Type}
    (turnsFromGod seeksFinite losesInfinite finitePositivePenalty : A → Prop)
    (a : A)
    (orientation : turnsFromGod a ∧ seeksFinite a)
    (loss : ∀ x, turnsFromGod x → losesInfinite x)
    (measure : ∀ x, seeksFinite x → finitePositivePenalty x) :
    losesInfinite a ∧ finitePositivePenalty a := ⟨loss a orientation.1, measure a orientation.2⟩

/-- I-II.87.5. An excessive attachment compatible with the due end lacks the aversion required for eternal debt. -/
theorem a_disorder_preserving_the_end_has_no_eternal_debt
    {A : Type}
    (retainsEnd aversion eternalDebt : A → Prop)
    (a : A)
    (attachment : retainsEnd a)
    (order : ∀ x, retainsEnd x → ¬ aversion x)
    (liability : ∀ x, eternalDebt x → aversion x) :
    ¬ eternalDebt a := fun h => order a attachment (liability a h)

/-- I-II.87.6. The removal of guilt and the voluntary restoration of the disturbed order concern different aspects. -/
theorem forgiveness_can_leave_a_debt_of_satisfaction
    {A : Type}
    (reconciled guilt restitutionDue satisfaction : A → Prop)
    (a : A)
    (returnToGod : reconciled a)
    (remission : ∀ x, reconciled x → ¬ guilt x)
    (disorderLeft : restitutionDue a)
    (restoration : ∀ x, restitutionDue x → satisfaction x) :
    ¬ guilt a ∧ satisfaction a := ⟨remission a returnToGod, restoration a disorderLeft⟩

/-- I-II.87.7. A hardship ordered to growth can be medicinal and burdensome without being retribution for the sufferer’s own offense. -/
theorem a_medicinal_trial_does_not_infer_a_personal_fault
    {A : Type}
    (burdensome forGrowth personalRetribution medicinal : A → Prop)
    (a : A)
    (trial : burdensome a ∧ forGrowth a)
    (innocence : ¬ personalRetribution a)
    (treatment : ∀ x, burdensome x → forGrowth x → medicinal x) :
    medicinal a ∧ ¬ personalRetribution a := ⟨treatment a trial.1 trial.2, innocence⟩

/-- I-II.87.8. Aquinas distinguishes voluntarily bearing another’s satisfaction from undergoing loss of spiritual good for another’s guilt. -/
theorem spiritual_loss_as_punishment_requires_personal_fault
    {A : Type}
    (personallyGuilty spiritualPenalty bearsSatisfaction : A → Prop)
    (a : A)
    (assumesBurden : bearsSatisfaction a)
    (innocent : ¬ personallyGuilty a)
    (responsibility : ∀ x, spiritualPenalty x → personallyGuilty x) :
    bearsSatisfaction a ∧ ¬ spiritualPenalty a := ⟨assumesBurden, fun h => innocent (responsibility a h)⟩

end Aquinas.MoralPenalDebt
