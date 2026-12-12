import Scholasticism.Aquinas.ClemencyAndMeekness

namespace Aquinas.AngerAndItsMeasure

/-- II-II.158.1, co.. Aquinas distinguishes anger in accord with due reason from the excess or defect making it a vice. -/
theorem anger_as_a_passion_can_be_governed_by_reason
    {A : Type}
    (anger governedByReason viciousAnger : A → Prop)
    (response : A)
    (passion : anger response)
    (measure : governedByReason response)
    (defect : ∀ a, viciousAnger a → ¬ governedByReason a) :
    ∃ a, anger a ∧ ¬ viciousAnger a := ⟨response, passion, fun h => defect response h measure⟩

/-- II-II.158.2, co.. A person can seek a just response and yet be disproportionately angry. -/
theorem a_just_object_does_not_by_itself_secure_a_due_mode_of_anger
    {A : Type}
    (justObject undueIntensity entirelyWellOrdered : A → Prop)
    (response : A)
    (objectOfAct : justObject response)
    (excess : undueIntensity response)
    (measure : ∀ a, entirelyWellOrdered a → ¬ undueIntensity a) :
    ¬ (∀ a, justObject a → entirelyWellOrdered a) := fun h => measure response (h response objectOfAct) excess

/-- II-II.158.3, co.. Deliberately willing grave unjust redress opposes both justice and charity in the article’s evaluation. -/
theorem unjust_intention_and_excessive_intensity_supply_different_grounds_of_gravity
    {A : Type}
    (willsGraveInjustice contraryToCharity gravelyDisordered : A → Prop)
    (response : A)
    (purpose : willsGraveInjustice response)
    (injury : ∀ a, willsGraveInjustice a → contraryToCharity a)
    (gravity : ∀ a, contraryToCharity a → gravelyDisordered a) :
    gravelyDisordered response := gravity response (injury response purpose)

/-- II-II.158.4, co.. The angry person can seek another’s loss under a perceived good of redress, a distinction from seeking another’s evil simply. -/
theorem anger_and_hatred_do_not_have_identical_intended_objects
    {A : Type}
    (seeksRedress desiresEvilSimply seeksLoss : A → Prop)
    (anger : A)
    (motive : seeksRedress anger)
    (loss : ∀ a, seeksRedress a → seeksLoss a)
    (distinction : ¬ desiresEvilSimply anger) :
    ∃ a, seeksLoss a ∧ ¬ desiresEvilSimply a := ⟨anger, loss anger motive, distinction⟩

/-- II-II.158.5, co.. Aquinas separates faults in the origin of an angry movement from those in its duration or the obstinacy of its end. -/
theorem quick_onset_and_long_retention_can_distinguish_cases_of_anger
    {A : Type}
    (quickToAnger holdsAngerLong : A → Prop)
    (shortFlare slowGrudge : A)
    (quick : quickToAnger shortFlare ∧ ¬ holdsAngerLong shortFlare)
    (lingering : ¬ quickToAnger slowGrudge ∧ holdsAngerLong slowGrudge) :
    (∃ a, quickToAnger a ∧ ¬ holdsAngerLong a) ∧ (∃ a, ¬ quickToAnger a ∧ holdsAngerLong a) := ⟨⟨shortFlare, quick⟩, ⟨slowGrudge, lingering⟩⟩

/-- II-II.158.6, co.. Aquinas gives both the appearance of desirable justice and the precipitancy of anger as explanations of its causal role. -/
theorem anger_can_origin_additional_faults_through_end_and_impulse
    {A : Type}
    (apparentJustice motivatesByEnd hastyImpulse promptsHastyAct : A → Prop)
    (response : A)
    (objectOfAct : apparentJustice response)
    (impulse : hastyImpulse response)
    (attraction : ∀ a, apparentJustice a → motivatesByEnd a)
    (haste : ∀ a, hastyImpulse a → promptsHastyAct a) :
    motivatesByEnd response ∧ promptsHastyAct response := ⟨attraction response objectOfAct, haste response impulse⟩

/-- II-II.158.7, co.. The list distinguishes effects within the agent, in speech and in action. -/
theorem an_inward_grievance_can_disturb_speech_and_exterior_conduct
    {A : Type}
    (angryPreoccupation disruptsSpeech disruptsAction : A → Prop)
    (grievance : A)
    (anger : angryPreoccupation grievance)
    (verbal : ∀ a, angryPreoccupation a → disruptsSpeech a)
    (conduct : ∀ a, angryPreoccupation a → disruptsAction a) :
    disruptsSpeech grievance ∧ disruptsAction grievance := ⟨verbal grievance anger, conduct grievance anger⟩

/-- II-II.158.8, co.. The article distinguishes absence of excessive passion from failure of the rational will to respond where justice requires it. -/
theorem failure_to_will_a_due_correction_can_be_a_defect
    {A : Type}
    (correctionDue declinesDueResponse rightlyOrdered : A → Prop)
    (response : A)
    (duty : correctionDue response)
    (omission : declinesDueResponse response)
    (criterion : ∀ a, correctionDue a → rightlyOrdered a → ¬ declinesDueResponse a) :
    ¬ rightlyOrdered response := fun h => criterion response duty h omission

end Aquinas.AngerAndItsMeasure
