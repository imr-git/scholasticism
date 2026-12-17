import Scholasticism.Aquinas.ReviewOfJudgmentsAndTheLimitsOfASentenceDisputed
import Scholasticism.Aquinas.JusticeAndWitnesses

namespace Aquinas.WitnessingConfidenceAndTheMeasureOfEvidenceDisputed

/-- II-II.70.1, arg. 1. Augustine reads the Genesis narrative as Abraham leaving part of the truth unstated. The preceding question distinguishes omission and false assertion. -/
theorem augustines_reading_of_abraham_distinguishes_omission_from_asserting_a_falsehood
    {A : Type}
    (omitsStatement assertsFalsehood : A → Prop)
    (silence : A)
    (omission : omitsStatement silence)
    (noAssertion : ¬ assertsFalsehood silence) :
    ¬ (∀ a, omitsStatement a → assertsFalsehood a) := Aquinas.JusticeAndTheAccused.silence_about_a_fact_and_asserting_its_negation_are_distinct omitsStatement assertsFalsehood silence omission noAssertion

/-- II-II.70.1, arg. 2. The objection invokes Proverbs 11 on fidelity to a friend. One binding confidence rules out a duty to disclose every confidence. -/
theorem the_objection_from_proverbs_shows_why_a_duty_to_disclose_every_confidence_is_too_broad
    {C : Type}
    (confidence owesDisclosure : C → Prop)
    (entrustedMatter : C)
    (entrustment : confidence entrustedMatter)
    (fidelity : ¬ owesDisclosure entrustedMatter) :
    ¬ (∀ c, confidence c → owesDisclosure c) := fun h => fidelity (h entrustedMatter entrustment)

/-- II-II.70.1, arg. 3. The objector cites a medieval restriction on clergy in capital cases to dispute an obligation covering every office and case. -/
theorem the_clerical_exception_challenges_an_unqualified_duty_to_testify_in_every_case
    {P C : Type}
    (memberOfClergy : P → Prop)
    (mustTestify : P → C → Prop)
    (minister : P)
    (caseInPoint : C)
    (office : memberOfClergy minister)
    (historicalLimit : ¬ mustTestify minister caseInPoint) :
    ¬ (∀ p c, memberOfClergy p → mustTestify p c) := fun h => historicalLimit (h minister caseInPoint office)

/-- II-II.70.1, s. c.. The contrary cites Augustine on a person who withholds needed help and another who intends harm by a falsehood. -/
theorem augustines_contrast_assigns_different_grounds_to_the_wrongful_failure_to_help_and_the_false_witness
    {A M : Type}
    (motive : A → M)
    (omission falseWitness : A)
    (refusesHelp intendsInjury : M)
    (first : motive omission = refusesHelp)
    (second : motive falseWitness = intendsInjury)
    (groundsDiffer : refusesHelp ≠ intendsInjury) :
    omission ≠ falseWitness := fun h => groundsDiffer (first.symm.trans ((congrArg motive h).trans second))

/-- II-II.70.1, ad 1. Aquinas reads Augustine’s case as lacking both a lawful demand and a particular injury from omission. -/
theorem the_genesis_example_is_limited_to_absent_compulsion_and_absent_particular_injury
    {C : Type}
    (lawfulCompulsion particularHarm augustineCase : C → Prop)
    (matter : C)
    (reading : augustineCase matter)
    (conditions : ∀ c, augustineCase c → ¬ lawfulCompulsion c ∧ ¬ particularHarm c) :
    ¬ lawfulCompulsion matter ∧ ¬ particularHarm matter := conditions matter reading

/-- II-II.70.1, ad 2. The reply assigns sacramental confession its own ground. For ordinary confidences it denies that a new promise can cancel a prior duty to another. -/
theorem an_ordinary_promise_of_secrecy_cannot_cancel_a_prior_due_to_someone_in_serious_danger
    {C : Type}
    (ordinaryConfidence antecedentDuty promiseCancelsDuty : C → Prop)
    (matter : C)
    (promise : ordinaryConfidence matter)
    (due : antecedentDuty matter)
    (priority : ∀ c, antecedentDuty c → ¬ promiseCancelsDuty c) :
    ordinaryConfidence matter ∧ ¬ promiseCancelsDuty matter := ⟨promise, priority matter due⟩

/-- II-II.70.1, ad 3. Aquinas explicitly applies the incompatibility argued earlier for ministers of the altar to participation in this class of historical cases. -/
theorem aquinas_applies_his_earlier_account_of_clerical_office_to_the_medieval_testimony_restriction
    {P A : Type}
    (holdsOffice : P → Prop)
    (incompatibleWithOffice : A → Prop)
    (permittedInOffice : P → A → Prop)
    (minister : P)
    (deed : A)
    (vocation : holdsOffice minister)
    (conflict : incompatibleWithOffice deed)
    (fidelity : ∀ p a, holdsOffice p → permittedInOffice p a → ¬ incompatibleWithOffice a) :
    ¬ permittedInOffice minister deed := Aquinas.CharityAndPublicPeace.a_role_can_exclude_an_act_on_account_of_its_own_office holdsOffice incompatibleWithOffice permittedInOffice minister deed vocation conflict fidelity

/-- II-II.70.2, arg. 1. The story of Naboth in 1 Kings 21, Vulgate 3 Kings, supplies two agreeing but false witnesses. -/
theorem the_two_witnesses_against_naboth_supply_a_scriptural_counterexample_to_infallibility
    {C : Type}
    (pairedTestimony trueAllegation : C → Prop)
    (naboth : C)
    (witnesses : pairedTestimony naboth)
    (injustice : ¬ trueAllegation naboth) :
    ¬ (∀ c, pairedTestimony c → trueAllegation c) := fun h => injustice (h naboth witnesses)

/-- II-II.70.2, arg. 2. The objection points to a discrepancy between witnesses. Its conclusion requires the premise that any discrepancy defeats warrant. -/
theorem the_objection_from_discrepancies_needs_complete_agreement_to_be_a_condition_of_testimonial_warrant
    {R : Type}
    (agreesInEverything warranted : R → Prop)
    (reports : R)
    (discrepancy : ¬ agreesInEverything reports)
    (proposedStandard : ∀ r, warranted r → agreesInEverything r) :
    ¬ warranted reports := fun h => discrepancy (proposedStandard reports h)

/-- II-II.70.2, arg. 3. The objector cites four exceptional medieval witness counts. Their arithmetic ordering leaves the scope of the cited rule to the reply. -/
theorem the_figures_cited_for_four_medieval_clerical_proceedings_all_exceed_the_ordinary_three :
    (3 : Nat) < 7 ∧ 7 < 28 ∧ 28 < 44 ∧ 44 < 72 := by decide

/-- II-II.70.2, s. c.. The contrary reads Deuteronomy 17 and 19 as requiring two or three witnesses. Both alternatives exclude a solitary witness. -/
theorem deuteronomy_provides_a_minimum_number_in_the_rule_cited_by_the_contrary
    (witnesses : Nat)
    (deuteronomy : witnesses = 2 ∨ witnesses = 3) :
    1 < witnesses := by omega

/-- II-II.70.2, ad 1. Aquinas answers that any prescribed number can err, citing Exodus 23. For every positive panel size the countermodel lets every member affirm a false proposition. Its probabilistic evidential weight remains open. -/
theorem no_positive_number_of_agreeing_witnesses_logically_guarantees_the_truth_of_their_account
    (n : Nat) :
    ∃ (report : Nat → Bool) (fact : Bool),
      (∀ i, i < n + 1 → report i = true) ∧ fact = false ∧ report 0 ≠ fact :=
  ⟨fun _ => true, false, fun _ _ => rfl, rfl, by decide⟩

def CompatibleTimes {T : Type} : Option T → Option T → Prop
  | some x, some y => x = y
  | _, _ => True

/-- II-II.70.2, ad 2. Aquinas distinguishes conflicting material testimony from one person’s failure to remember a detail. A partial report is compatible with either time, whereas two positive reports must agree on their material time. -/
theorem failure_to_remember_a_time_differs_from_positively_locating_the_same_event_at_two_conflicting_times
    {T : Type} (x y : T) :
    CompatibleTimes none (some x) ∧ (CompatibleTimes (some x) (some y) ↔ x = y) :=
  ⟨True.intro, Iff.rfl⟩

/-- II-II.70.2, ad 3. The reply restricts the figures to specified offices in the Roman church and gives historical reasons about office, hostility and institutional standing. Its formal consequence concerns scope. -/
theorem a_special_procedural_threshold_for_a_named_historical_office_does_not_determine_the_general_threshold
    {F : Type}
    (threshold : F → Nat)
    (ordinary special : F)
    (generalRule : threshold ordinary = 2)
    (particularRule : threshold special = 7) :
    threshold ordinary ≠ threshold special := by omega

end Aquinas.WitnessingConfidenceAndTheMeasureOfEvidenceDisputed
