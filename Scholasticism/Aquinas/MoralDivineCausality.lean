import Scholasticism.Aquinas.MoralMalice

namespace Aquinas.MoralDivineCausality

/-- I-II.79.1. Withholding assistance under a just order does not meet the condition for imputing the subsequent fault to its omission. -/
theorem an_omission_is_imputable_only_if_aid_was_due
    {A : Type}
    (aidDue imputableOmission justWithholding : A → Prop)
    (caseAtHand : A)
    (justice : justWithholding caseAtHand)
    (obligation : ∀ x, justWithholding x → ¬ aidDue x)
    (omission : ∀ x, imputableOmission x → aidDue x) :
    ¬ imputableOmission caseAtHand := fun h => obligation caseAtHand justice (omission caseAtHand h)

/-- I-II.79.2. The act insofar as it has being depends on a first cause, while its defect traces to the deficient secondary cause. -/
theorem the_act_and_its_defect_answer_to_distinct_causes
    {A C : Type}
    (positiveCause deficientCause : A → C → Prop)
    (being defective : A → Prop)
    (divine creature : C)
    (a : A)
    (actExists : being a)
    (disorder : defective a)
    (dependence : ∀ x, being x → positiveCause x divine)
    (secondary : ∀ x, defective x → deficientCause x creature) :
    positiveCause a divine ∧ deficientCause a creature := ⟨dependence a actExists, secondary a disorder⟩

/-- I-II.79.3. The human act of clinging to evil and the judicial withdrawal of illumination have different agents. -/
theorem hardening_has_an_active_and_a_privative_aspect
    {A C : Type}
    (clingsToEvil aidWithheld : A → Prop)
    (causeOfAversion causeOfWithdrawal : A → C → Prop)
    (a : A)
    (sinner god : C)
    (adhesion : clingsToEvil a)
    (privation : aidWithheld a)
    (choice : ∀ x, clingsToEvil x → causeOfAversion x sinner)
    (judgmentRule : ∀ x, aidWithheld x → causeOfWithdrawal x god) :
    causeOfAversion a sinner ∧ causeOfWithdrawal a god := ⟨choice a adhesion, judgmentRule a privation⟩

/-- I-II.79.4. A temporary blindness ordered by mercy toward restoration supplies a case in which the ultimate effect is medicinal. -/
theorem a_temporal_privation_can_serve_a_medicinal_end
    {A : Type}
    (blindness orderedToHealing medicinal : A → Prop)
    (a : A)
    (privation : blindness a)
    (mercy : orderedToHealing a)
    (therapeutic : ∀ x, orderedToHealing x → medicinal x) :
    ∃ x, blindness x ∧ medicinal x := ⟨a, privation, therapeutic a mercy⟩

end Aquinas.MoralDivineCausality
