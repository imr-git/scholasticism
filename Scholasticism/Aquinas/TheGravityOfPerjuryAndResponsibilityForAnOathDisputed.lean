import Scholasticism.Aquinas.WhatIsSwornAndWhatTheSpeakerBelievesDisputed

namespace Aquinas.TheGravityOfPerjuryAndResponsibilityForAnOathDisputed

/-- II-II.98.3, arg. 1. The objection treats the cited decretal’s lesser penalty as evidence about the underlying offense. The inference requires a rule connecting every grave fault with that penalty. -/
theorem leniency_for_an_oath_obtained_under_duress_only_settles_its_gravity_if_penalty_measures_guilt
    {A : Type}
    (deservesFullPenalty grave : A → Prop)
    (omission : A)
    (leniency : ¬ deservesFullPenalty omission)
    (measure : ∀ a, grave a → deservesFullPenalty a) :
    ¬ grave omission := fun h => leniency (measure omission h)

/-- II-II.98.3, arg. 2. The objection compares everyday speech invoking God with solemn speech invoking the Gospel. A comparison depending on equal deliberation fails to apply where deliberation differs. -/
theorem a_comparison_of_witnesses_does_not_remove_the_question_of_awareness_when_someone_misspeaks
    {A : Type}
    (deliberate : A → Prop)
    (solemnOath unwittingSlip : A)
    (solemn : deliberate solemnOath)
    (inadvertence : ¬ deliberate unwittingSlip) :
    ¬ (deliberate solemnOath ↔ deliberate unwittingSlip) := fun h => inadvertence (h.mp solemn)

/-- II-II.98.3, arg. 3. The objection argues from a legal consequence of some instances of perjury. Its premise about a false assertion leaves open whether every grave sin has that legal consequence. -/
theorem lack_of_automatic_infamy_excludes_a_grave_fault_only_if_all_grave_faults_incur_it
    {A : Type}
    (automaticInfamy grave : A → Prop)
    (falseAssertion : A)
    (noAutomatic : ¬ automaticInfamy falseAssertion)
    (bridge : ∀ a, grave a → automaticInfamy a) :
    ¬ grave falseAssertion := fun h => noAutomatic (bridge falseAssertion h)

/-- II-II.98.3, s. c.. Leviticus 19 supplies the prohibition. The contrary separately assumes the classification of offenses that oppose such a divine precept. -/
theorem the_levitical_prohibition_and_the_gravity_premise_jointly_yield_the_contrary_on_perjury
    {A : Type}
    (opposesDivinePrecept grave : A → Prop)
    (perjury : A)
    (leviticus : opposesDivinePrecept perjury)
    (gravity : ∀ a, opposesDivinePrecept a → grave a) :
    grave perjury := gravity perjury leviticus

/-- II-II.98.3, ad 1. Aquinas refers back to the distinction between the coercer’s claim and the obligation concerning lawful matter before God. On the hypothesis that the latter persists, a lesser penalty does not erase the distinction of recipients. Aquinas also allows an authoritative release. -/
theorem leniency_in_a_case_of_duress_is_compatible_with_a_distinct_obligation_of_conscience
    {A P : Type}
    (owesUnderOath : A → P → Prop)
    (lesserPenalty : A → Prop)
    (undertaking : A)
    (coercer god : P)
    (noHumanTitle : ¬ owesUnderOath undertaking coercer)
    (conscience : owesUnderOath undertaking god)
    (mitigated : lesserPenalty undertaking) :
    (coercer ≠ god ∧ ¬ (∀ p, owesUnderOath undertaking p)) ∧ lesserPenalty undertaking := ⟨Aquinas.SincereIntentionAndTheTwoDebtsOfAnOathDisputed.removal_of_the_extorters_claim_and_a_duty_of_conscience_are_distinguished_by_their_recipients owesUnderOath undertaking coercer god noHumanTitle conscience, mitigated⟩

/-- II-II.98.3, ad 2. Aquinas makes lack of awareness relevant when it removes the intention to swear. A deliberate joke can invoke the witness knowingly and so does not furnish the same excuse. -/
theorem an_unnoticed_slip_lacks_the_intention_to_swear_that_a_deliberate_joke_can_retain
    {A : Type}
    (intendsOath formalPerjury : A → Prop)
    (slip joke : A)
    (unnoticed : ¬ intendsOath slip)
    (deliberate : intendsOath joke)
    (intentionRequired : ∀ a, formalPerjury a → intendsOath a) :
    (¬ formalPerjury slip) ∧ ¬ (∀ a, a = joke → ¬ intendsOath a) := ⟨fun h => unnoticed (intentionRequired slip h), fun h => h joke rfl deliberate⟩

/-- II-II.98.3, ad 3. The reply distinguishes automatic infamy from the consequence of a definitive sentence in the historical law cited. A grave false assertion without automatic infamy suffices to defeat the objection’s universal premise. -/
theorem a_judgment_of_grave_fault_and_a_declaration_of_infamy_can_have_distinct_conditions
    {A : Type}
    (grave automaticInfamy : A → Prop)
    (falseAssertion : A)
    (moral : grave falseAssertion)
    (requiresSentence : ¬ automaticInfamy falseAssertion) :
    ¬ (∀ a, grave a → automaticInfamy a) := fun h => requiresSentence (h falseAssertion moral)

/-- II-II.98.4, arg. 1. The objector infers the demand is idle when truth is already known and culpable when falsehood is expected. This proves a universal objection only under its additional assumption that the cases cover every demand. -/
theorem the_objections_dilemma_about_requesting_an_oath_needs_its_two_knowledge_cases_to_be_exhaustive
    {A : Type}
    (alreadyCertain expectsFalse objectionApplies : A → Prop)
    (alternatives : ∀ a, alreadyCertain a ∨ expectsFalse a)
    (idle : ∀ a, alreadyCertain a → objectionApplies a)
    (inducement : ∀ a, expectsFalse a → objectionApplies a) :
    ∀ a, objectionApplies a := fun a => (alternatives a).elim (idle a) (inducement a)

/-- II-II.98.4, arg. 2. The objection proceeds from the allegedly lesser participation to the greater. Its first step requires that merely receiving the oath entail consent to the speaker’s fault. -/
theorem the_objection_from_receiving_to_requiring_an_oath_depends_on_attributing_consent_to_the_recipient
    {A : Type}
    (receives consents culpable : A → Prop)
    (impliedConsent : ∀ a, receives a → consents a)
    (gravity : ∀ a, consents a → culpable a) :
    ∀ a, receives a → culpable a := fun a h => gravity a (impliedConsent a h)

/-- II-II.98.4, arg. 3. The objection appeals to Leviticus 5. Knowing the testimony to be false and witnessing it are both conditions in the reading Aquinas addresses. -/
theorem the_witness_in_leviticus_is_taken_to_owe_disclosure_on_the_objections_reading
    {P : Type}
    (knowsFalse witness dutyToDeclare : P → Prop)
    (person : P)
    (knowledge : knowsFalse person)
    (present : witness person)
    (reading : ∀ p, knowsFalse p → witness p → dutyToDeclare p) :
    dutyToDeclare person := reading person knowledge present

/-- II-II.98.4, s. c.. The contrary cites Augustine on a pledge given through what his account calls false gods. A judgment about receiving that pledge reaches a demand for false testimony only under a further analogy. -/
theorem the_contrarys_analogy_needs_a_bridge_from_receiving_a_pledge_to_requesting_false_testimony
    {A : Type}
    (permitted : A → Prop)
    (receivingPledge requiringOath : A)
    (augustine : permitted receivingPledge)
    (parity : permitted receivingPledge → permitted requiringOath) :
    permitted requiringOath := parity augustine

/-- II-II.98.4, ad 1. Aquinas identifies the case excluded by the proposed dilemma. A person can doubt the fact and expect the witness to speak truly without knowing already that the testimony will be true or false. -/
theorem someone_can_expect_truthful_testimony_while_still_lacking_knowledge_of_the_fact
    {P : Type}
    (expectsTruth knowsTruth knowsFalse : P → Prop)
    (petitioner : P)
    (trust : expectsTruth petitioner)
    (uncertainty : ¬ knowsTruth petitioner)
    (noKnowledgeOfFalsehood : ¬ knowsFalse petitioner) :
    expectsTruth petitioner ∧ ¬ (∀ p, knowsTruth p ∨ knowsFalse p) := ⟨trust, fun h => (h petitioner).elim uncertainty noKnowledgeOfFalsehood⟩

/-- II-II.98.4, ad 2. Augustine distinguishes receiving the pledge from compelling the false oath on one’s own initiative. Receipt without that initiative falls outside the exception specified in this reply. -/
theorem augustines_distinction_turns_on_the_receivers_own_initiative_in_exacting_a_known_false_oath
    {A : Type}
    (receives activelyCompels knownFalse exceptionApplies : A → Prop)
    (receipt : A)
    (given : receives receipt)
    (noDemand : ¬ activelyCompels receipt)
    (exceptionScope : ∀ a, exceptionApplies a → activelyCompels a ∧ knownFalse a) :
    receives receipt ∧ ¬ exceptionApplies receipt := ⟨given, fun h => noDemand (exceptionScope receipt h).1⟩

/-- II-II.98.4, ad 3. Aquinas says Leviticus leaves the recipient and order unspecified. For the private case without injury to another, he invokes the earlier account of correction. Its example can promote amendment while preserving reputation. The stated exception for injury to another limits the application. -/
theorem the_earlier_argument_on_fraternal_correction_applies_to_private_perjury_without_injury_to_another
    {A : Type}
    (restores protectsReputation : A → Prop)
    (correction : A)
    (withinPrivateCase : Prop)
    (amendment : restores correction)
    (discretion : protectsReputation correction)
    (privateCase : withinPrivateCase) :
    withinPrivateCase ∧ ¬ (∀ a, restores a → ¬ protectsReputation a) := ⟨privateCase, Aquinas.CharityAndCorrection.private_amendment_can_preserve_both_conscience_and_reputation restores protectsReputation correction amendment discretion⟩

/-- II-II.98.4, ad 4. Aquinas answers the contrary separately. A recipient can make use of the truthful pledge already offered, insofar as it supplies fidelity. An untruthful pledge lacks the good cited in the analogy, and the argument gives no license to induce a wrongful act. -/
theorem the_truthful_pledge_has_a_good_of_fidelity_that_a_false_attestation_cannot_supply
    {A : Type}
    (providesFidelity usefulUnderThisTitle : A → Prop)
    (truePledge falsePledge : A)
    (truthful : providesFidelity truePledge)
    (untruthful : ¬ providesFidelity falsePledge)
    (title : ∀ a, usefulUnderThisTitle a ↔ providesFidelity a) :
    usefulUnderThisTitle truePledge ∧ ¬ usefulUnderThisTitle falsePledge := ⟨(title truePledge).mpr truthful, fun h => untruthful ((title falsePledge).mp h)⟩

end Aquinas.TheGravityOfPerjuryAndResponsibilityForAnOathDisputed
