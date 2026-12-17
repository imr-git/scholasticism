import Scholasticism.Aquinas.MoralSinGravity

namespace Aquinas.MoralSinSubject

/-- I-II.74.1. The act remains in its agent and its proper subject is the power originating the voluntary act. -/
theorem will_is_a_subject_of_voluntary_fault
    {A P : Type}
    (principle subjectOf : A → P → Prop)
    (voluntaryFault : A → Prop)
    (will : P)
    (a : A)
    (fault : voluntaryFault a)
    (source : ∀ x, voluntaryFault x → principle x will)
    (immanent : ∀ x p, principle x p → subjectOf x p) :
    subjectOf a will := immanent a will (source a fault)

/-- I-II.74.2. A faculty distinct from the will can be a subject of sin by acting under the will’s command. -/
theorem command_extends_voluntariness_to_other_powers
    {P : Type}
    (commanded eligible : P → Prop)
    (faculty will : P)
    (distinct : faculty ≠ will)
    (control : commanded faculty)
    (participation : ∀ p, commanded p → eligible p) :
    ∃ p, p ≠ will ∧ eligible p := ⟨faculty, distinct, participation faculty control⟩

/-- I-II.74.3. A sensitive movement can be ordered by will and can depart from its due measure. -/
theorem sensitive_appetite_can_participate_in_voluntary_disorder
    {A : Type}
    (voluntary disordered culpable : A → Prop)
    (movement : A)
    (control : voluntary movement)
    (wrong : disordered movement)
    (imputation : ∀ x, voluntary x → disordered x → culpable x) :
    culpable movement := imputation movement control wrong

/-- I-II.74.4. Mortal disorder regarding the ultimate end presupposes a power capable of ordering to an end. -/
theorem sensitive_appetite_alone_cannot_reverse_the_last_end
    {P : Type}
    (canOrderLastEnd capableMortal : P → Prop)
    (sense : P)
    (faculty : ¬ canOrderLastEnd sense)
    (aversion : ∀ p, capableMortal p → canOrderLastEnd p) :
    ¬ capableMortal sense := fun h => faculty (aversion sense h)

/-- I-II.74.5. A failure of reason to know is imputable where its object is both accessible and due to be known. -/
theorem culpable_error_requires_the_possibility_and_duty_of_knowing
    {A : Type}
    (fails knowsPossible dutyToKnow negligent : A → Prop)
    (caseAtHand : A)
    (omission : fails caseAtHand)
    (ability : knowsPossible caseAtHand)
    (duty : dutyToKnow caseAtHand)
    (negligence : ∀ x, fails x → knowsPossible x → dutyToKnow x → negligent x) :
    negligent caseAtHand := negligence caseAtHand omission ability duty

/-- I-II.74.6. Reason can be at fault by allowing a recognized disorder to persist within its power to restrain. -/
theorem deliberately_allowing_disorder_implicates_reason
    {A : Type}
    (judgedDisordered canRestrain permits failureOfDirection : A → Prop)
    (movement : A)
    (awareness : judgedDisordered movement)
    (power : canRestrain movement)
    (delay : permits movement)
    (office : ∀ x, judgedDisordered x → canRestrain x → permits x → failureOfDirection x) :
    failureOfDirection movement := office movement awareness power delay

/-- I-II.74.7. Final consent to action belongs to the power exercising the last judgment according to a higher norm. -/
theorem final_consent_calls_on_the_higher_rule
    {A : Type}
    (finalConsent lastJudgment higherReason : A → Prop)
    (a : A)
    (consent : finalConsent a)
    (decision : ∀ x, finalConsent x → lastJudgment x)
    (jurisdiction : ∀ x, lastJudgment x → higherReason x) :
    higherReason a := jurisdiction a (decision a consent)

/-- I-II.74.8. Deliberately choosing delight in a gravely disordered act can signify voluntary conformity to the act itself. -/
theorem consent_to_delight_can_conform_the_will_to_its_object
    {A : Type}
    (consentsToDelightInGraveAct conformsToGraveObject mortal : A → Prop)
    (a : A)
    (choice : consentsToDelightInGraveAct a)
    (objectSought : ∀ x, consentsToDelightInGraveAct x → conformsToGraveObject x)
    (ruleOfChoice : ∀ x, conformsToGraveObject x → mortal x) :
    mortal a := ruleOfChoice a (objectSought a choice)

/-- I-II.74.9. Consent to a disorder which preserves the last end need not involve a mortal turning away. -/
theorem higher_deliberation_does_not_change_a_venial_object_into_aversion
    {A : Type}
    (consent retainsEnd mortal : A → Prop)
    (a : A)
    (deliberation : consent a)
    (venialObject : retainsEnd a)
    (aversion : ∀ x, mortal x → ¬ retainsEnd x) :
    consent a ∧ ¬ mortal a := ⟨deliberation, fun m => aversion a m venialObject⟩

/-- I-II.74.10. A sudden movement of higher reason can lack the deliberation required for mortal guilt in the same matter. -/
theorem a_sudden_movement_differs_from_deliberate_incredulity
    {A : Type}
    (graveMatter deliberate mortal : A → Prop)
    (suggestion : A)
    (matter : graveMatter suggestion)
    (sudden : ¬ deliberate suggestion)
    (consent : ∀ x, mortal x → deliberate x) :
    graveMatter suggestion ∧ ¬ mortal suggestion := ⟨matter, fun h => sudden (consent suggestion h)⟩

end Aquinas.MoralSinSubject
