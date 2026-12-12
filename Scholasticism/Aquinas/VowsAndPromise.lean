import Scholasticism.Aquinas.TithesAndSupport

namespace Aquinas.VowsAndPromise

/-- II-II.88.1, co.. Deliberation grounds a purpose of will, and the purpose is expressed in the promise completing a vow. -/
theorem a_vow_implies_purpose_and_prior_deliberation
    {A : Type}
    (vow promise purpose deliberated : A → Prop)
    (completion : ∀ a, vow a → promise a)
    (commitment : ∀ a, promise a → purpose a)
    (counsel : ∀ a, purpose a → deliberated a) :
    ∀ a, vow a → promise a ∧ purpose a ∧ deliberated a := fun a h => ⟨completion a h, commitment a (completion a h), counsel a (commitment a (completion a h))⟩

/-- II-II.88.2, co.. Promising presupposes a voluntary act, which excludes an event necessary independently of the agent’s willing. -/
theorem an_unavoidable_event_is_outside_the_subject_of_a_vow
    {A : Type}
    (fitMatter voluntary unavoidable : A → Prop)
    (freedom : ∀ a, fitMatter a → voluntary a)
    (necessity : ∀ a, unavoidable a → ¬ voluntary a) :
    ∀ a, unavoidable a → ¬ fitMatter a := fun a h k => necessity a h (freedom a k)

/-- II-II.88.3, co.. Failure to keep the promise falls under the infidelity opposed to the fidelity owed to God. -/
theorem fidelity_requires_fulfillment_of_a_vow_made_to_god
    {A : Type}
    (vowedToGod dueInFidelity kept : A → Prop)
    (commitment : A)
    (promise : vowedToGod commitment)
    (debt : ∀ a, vowedToGod a → dueInFidelity a)
    (faithful : ∀ a, dueInFidelity a → kept a) :
    kept commitment := faithful commitment (debt commitment promise)

/-- II-II.88.4, co.. Firming the promiser’s will toward a good act and informing the one addressed are distinct possible effects of a promise. -/
theorem a_vow_can_benefit_the_promiser_without_informing_its_recipient
    {A : Type}
    (steadiesWill benefitsVower informsGod : A → Prop)
    (vow : A)
    (resolution : steadiesWill vow)
    (good : ∀ a, steadiesWill a → benefitsVower a)
    (foreknowledge : ¬ informsGod vow) :
    ∃ a, benefitsVower a ∧ ¬ informsGod a := ⟨vow, good vow resolution, foreknowledge⟩

/-- II-II.88.5, co.. The promise orders its object to the one addressed, and in a vow this relation places the act of promising within religion. -/
theorem vowing_refers_a_promised_work_to_divine_service
    {A : Type}
    (promisedToGod orderedToDivineService actOfReligion : A → Prop)
    (vow : A)
    (promise : promisedToGod vow)
    (endOfPromise : ∀ a, promisedToGod a → orderedToDivineService a)
    (worship : ∀ a, orderedToDivineService a → actOfReligion a) :
    actOfReligion vow := worship vow (endOfPromise vow promise)

inductive Dedicated where
  | deed | futureChoice
  deriving DecidableEq

def dedicatedByPerformance (d : Dedicated) : Prop := d = .deed

def dedicatedUnderVow (_d : Dedicated) : Prop := True

/-- II-II.88.6, co. The fruit and tree analogy is modeled by strict inclusion of the present deed among what the promiser dedicates. -/
theorem a_performed_vow_dedicates_a_choice_as_well_as_an_act :
    (∀ d, dedicatedByPerformance d → dedicatedUnderVow d) ∧
      ∃ d, dedicatedUnderVow d ∧ ¬ dedicatedByPerformance d :=
  ⟨fun _ _ => True.intro, ⟨.futureChoice, True.intro, by simp [dedicatedByPerformance]⟩⟩

/-- II-II.88.7, co.. The solemnity proper to a religious vow is a spiritual consecration accompanying full dedication. -/
theorem ordination_and_profession_both_admit_spiritual_solemnization
    {A : Type}
    (fullyDedicated consecrated solemn : A → Prop)
    (orders profession : A)
    (ordered : fullyDedicated orders ∧ consecrated orders)
    (professed : fullyDedicated profession ∧ consecrated profession)
    (solemnization : ∀ a, fullyDedicated a → consecrated a → solemn a) :
    solemn orders ∧ solemn profession := ⟨solemnization orders ordered.1 ordered.2, solemnization profession professed.1 professed.2⟩

/-- II-II.88.8, co.. Where the act remains subject to another’s decision, absence of consent excludes the control required for a binding promise. -/
theorem a_vow_requires_control_over_what_it_binds
    {A : Type}
    (underAnother hasConsent inOwnPower firmlyBound : A → Prop)
    (act : A)
    (subjection : underAnother act)
    (noConsent : ¬ hasConsent act)
    (authority : ∀ a, underAnother a → inOwnPower a → hasConsent a)
    (power : ∀ a, firmlyBound a → inOwnPower a) :
    ¬ firmlyBound act := fun h => noConsent (authority act subjection (power act h))

/-- II-II.88.9, co.. In Aquinas’s account, a child’s early development of reason need not terminate a guardian’s power over the pledge. -/
theorem deliberative_capacity_and_freedom_from_guardianship_are_separate
    {P : Type}
    (deliberates underGuardianship irrevocablyBinds : P → Prop)
    (child : P)
    (earlyReason : deliberates child)
    (care : underGuardianship child)
    (guardianship : ∀ p, underGuardianship p → ¬ irrevocablyBinds p) :
    ¬ (∀ p, deliberates p → irrevocablyBinds p) := fun h => guardianship child care (h child earlyReason)

/-- II-II.88.10, co.. Aquinas distinguishes a release imposing a substitute from an unqualified dispensation. -/
theorem commutation_of_a_vow_involves_a_substitute_work
    {V A : Type}
    (requiresInstead : V → A → Prop)
    (releasedOriginal : V → Prop)
    (commutation dispensation : V)
    (substitute : A)
    (replaced : requiresInstead commutation substitute)
    (release : releasedOriginal dispensation)
    (absolute : ∀ a, ¬ requiresInstead dispensation a) :
    releasedOriginal dispensation ∧ commutation ≠ dispensation := ⟨release, fun h => absolute substitute (h ▸ replaced)⟩

/-- II-II.88.11, co.. Aquinas contrasts an obligation attached by institution with a condition he considers essential to religious profession. -/
theorem a_dispensation_cannot_remove_an_essential_condition_while_preserving_the_state
    {P : Type}
    (retainsReligiousState retainsContinenceDuty : P → Prop)
    (essential : ∀ p, retainsReligiousState p → retainsContinenceDuty p) :
    ¬ (∃ p, retainsReligiousState p ∧ ¬ retainsContinenceDuty p) := fun ⟨p, state, removed⟩ => removed (essential p state)

/-- II-II.88.12, co.. The recipient determines what fulfills a promise, and Aquinas invokes ecclesiastical representation in explaining a prelate’s office. -/
theorem dispensation_requires_authority_to_decide_for_the_recipient
    {P : Type}
    (grantsDispensation authorizedToDetermine representsRecipient : P → Prop)
    (office : ∀ p, grantsDispensation p → authorizedToDetermine p)
    (representation : ∀ p, authorizedToDetermine p → representsRecipient p) :
    ∀ p, grantsDispensation p → representsRecipient p := fun p h => representation p (office p h)

end Aquinas.VowsAndPromise
