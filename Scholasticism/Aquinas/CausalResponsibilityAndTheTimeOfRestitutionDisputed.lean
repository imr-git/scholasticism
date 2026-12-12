import Scholasticism.Aquinas.TheCreditorTheCustodianAndTheirClaimsDisputed

namespace Aquinas.CausalResponsibilityAndTheTimeOfRestitutionDisputed

/-- II-II.62.7, arg. 1. The objector identifies restitution with punishment of the recipient and treats actual receipt as necessary to the pertinent fault. -/
theorem classifying_restitution_solely_as_a_penalty_for_personal_receipt_would_exclude_every_other_ground
    {P : Type}
    (received liable culpable : P → Prop)
    (otherPerson : P)
    (noReceipt : ¬ received otherPerson)
    (penalReading : ∀ p, liable p → culpable p)
    (narrowGround : ∀ p, culpable p → received p) :
    ¬ liable otherPerson := fun h => noReceipt (narrowGround otherPerson (penalReading otherPerson h))

/-- II-II.62.7, arg. 2. The objection invokes multiple payment and a failed attempt. The numerical illustration proves its first concern for two complete payments and one positive shortfall. -/
theorem requiring_a_full_independent_payment_from_each_contributor_would_overcompensate_a_single_positive_loss
    {A : Type}
    (loss : A → Nat)
    (dispute : A)
    (positive : 0 < loss dispute) :
    loss dispute < loss dispute + loss dispute := by omega

/-- II-II.62.7, arg. 3. The objection questions an unlimited obligation to intervene at grave personal risk. The theorem isolates the relevance of a prior duty. -/
theorem liability_for_every_omission_regardless_of_the_persons_duty_would_include_acts_outside_that_duty
    {P : Type}
    (omitted dutyToIntervene owesForOmission : P → Prop)
    (bystander : P)
    (occasion : omitted bystander ∧ ¬ dutyToIntervene bystander)
    (liability : ∀ p, owesForOmission p → dutyToIntervene p) :
    omitted bystander ∧ ¬ owesForOmission bystander := ⟨occasion.1, fun h => occasion.2 (liability bystander h)⟩

/-- II-II.62.7, s. c.. The contrary quotes Romans 1 and argues by analogy to restitution. The proof limits the extension to consent that contributes causally to the wrong. -/
theorem romans_ones_attribution_to_consenters_extends_moral_responsibility_beyond_personal_execution
    {P : Type}
    (causalConsent morallyResponsible owesRepair : P → Prop)
    (participant : P)
    (consent : causalConsent participant)
    (paulinePremise : ∀ p, causalConsent p → morallyResponsible p)
    (repair : ∀ p, morallyResponsible p → causalConsent p → owesRepair p) :
    owesRepair participant := repair participant (paulinePremise participant consent) consent

/-- II-II.62.7, ad 1. Aquinas rejects the inference that only the immediate performer can sin. The claim concerns an effective causal contribution to a wrong. -/
theorem responsibility_for_causing_a_wrong_can_extend_beyond_the_person_who_performed_the_outward_act
    {P : Type}
    (performs contributes responsible : P → Prop)
    (otherPerson : P)
    (participation : contributes otherPerson ∧ ¬ performs otherPerson)
    (causalAttribution : ∀ p, contributes p → responsible p) :
    responsible otherPerson ∧ ¬ performs otherPerson := ⟨causalAttribution otherPerson participation.1, participation.2⟩

/-- II-II.62.7, ad 2. The number of grounds does not reopen the original creditor's settled balance. -/
theorem several_grounds_of_responsibility_do_not_multiply_a_creditors_right_to_one_full_repair
    (due held : Nat) (shortfall : held ≤ due) : due - (held + (due - held)) = 0 :=
  Aquinas.TheCreditorTheCustodianAndTheirClaimsDisputed.one_full_repair_leaves_no_further_shortfall_at_the_original_creditor
    due held shortfall

/-- II-II.62.7, ad 3. The reply qualifies its judgment of nonintervention by the obligations of the office charged with preserving justice. -/
theorem omission_can_be_attributed_on_an_official_ground_only_where_the_office_supplied_a_duty_to_act
    {P : Type}
    (omitted chargedByOffice liableOnOfficialGround : P → Prop)
    (person : P)
    (omission : omitted person)
    (noCharge : ¬ chargedByOffice person)
    (basis : ∀ p, liableOnOfficialGround p → chargedByOffice p) :
    omitted person ∧ ¬ liableOnOfficialGround person := ⟨omission, fun h => noCharge (basis person h)⟩

/-- II-II.62.8, arg. 1. The objection treats the affirmative formulation of restitution as exhausting the relevant precepts governing delay. -/
theorem the_general_timing_of_affirmative_precepts_would_allow_delay_only_if_no_negative_precept_also_applied
    {R : Type}
    (affirmative fixesEveryTime : R → Prop)
    (precept : R)
    (form : affirmative precept)
    (broadClaim : ∀ r, affirmative r → ¬ fixesEveryTime r) :
    ¬ fixesEveryTime precept := broadClaim precept form

/-- II-II.62.8, arg. 2. The objection adduces actual inability and the requirement of possibility. A single instance challenges universality, without removing the obligation in every other case. -/
theorem inability_to_pay_immediately_refutes_an_unrestricted_claim_of_immediate_physical_performance
    {P : Type}
    (canPayNow owesImmediatePerformance : P → Prop)
    (debtor : P)
    (inability : ¬ canPayNow debtor)
    (feasibility : ∀ p, owesImmediatePerformance p → canPayNow p) :
    ¬ (∀ p, owesImmediatePerformance p) := fun h => inability (feasibility debtor (h debtor))

/-- II-II.62.8, arg. 3. The objection treats time as one circumstance whose proper determination is always left open to prudence. -/
theorem treating_time_in_restitution_as_wholly_undetermined_extends_a_rule_about_prudential_circumstances_to_every_case
    {C : Type}
    (circumstance hasFixedRequirement : C → Prop)
    (timing : C)
    (classification : circumstance timing)
    (unrestricted : ∀ c, circumstance c → ¬ hasFixedRequirement c) :
    ¬ hasFixedRequirement timing := unrestricted timing classification

/-- II-II.62.8, s. c.. The contrary cites Leviticus 19 and extends by analogy to other debts. The proof establishes the stated case of accrued wages. -/
theorem leviticuss_rule_against_withholding_earned_wages_provides_a_case_in_which_a_debt_may_not_be_delayed
    {D : Type}
    (earnedWages due mayDelay : D → Prop)
    (wages : D)
    (employment : earnedWages wages)
    (maturity : due wages)
    (leviticus : ∀ d, earnedWages d → due d → ¬ mayDelay d) :
    ∃ d, due d ∧ ¬ mayDelay d := ⟨wages, maturity, leviticus wages employment maturity⟩

/-- II-II.62.8, ad 1. The reply reads the affirmative command together with the continuing prohibition of retaining another’s goods. The article’s prior result applies to unauthorized delay. -/
theorem the_affirmative_form_of_restitution_includes_a_negative_obligation_against_unjust_retention
    {G : Type}
    (returnDue returned authorizedDelay justifiedRetention : G → Prop)
    (thing : G)
    (debt : returnDue thing)
    (noReturn : ¬ returned thing)
    (noExtension : ¬ authorizedDelay thing)
    (remedy : ∀ g, returnDue g → justifiedRetention g → returned g ∨ authorizedDelay g) :
    ¬ justifiedRetention thing := Aquinas.JusticeAndRestitution.delay_without_the_owners_consent_can_continue_a_deprivation returnDue returned authorizedDelay justifiedRetention thing debt noReturn noExtension remedy

/-- II-II.62.8, ad 2. The reply distinguishes returning the goods now from asking the creditor for remission or a delay when immediate restitution is impossible. -/
theorem inability_to_make_immediate_payment_can_coexist_with_an_obligation_to_seek_an_extension
    {P : Type}
    (canPayNow owesImmediatePayment shouldSeekExtension : P → Prop)
    (debtor : P)
    (inability : ¬ canPayNow debtor)
    (feasibility : ∀ p, owesImmediatePayment p → canPayNow p)
    (outstanding : shouldSeekExtension debtor) :
    ¬ owesImmediatePayment debtor ∧ shouldSeekExtension debtor := ⟨fun h => inability (feasibility debtor h), outstanding⟩

/-- II-II.62.8, ad 3. Aquinas fixes a circumstance when omitting it would oppose the virtue. He applies this condition to an unauthorized deprivation continuing over time. -/
theorem timing_becomes_determinate_when_delay_itself_constitutes_a_continuing_injustice
    {A : Type}
    (delay wrongfulRetention permissible : A → Prop)
    (postponement : A)
    (unconsented : delay postponement)
    (continuation : ∀ a, delay a → wrongfulRetention a)
    (justice : ∀ a, permissible a → ¬ wrongfulRetention a) :
    ¬ permissible postponement := fun h => justice postponement h (continuation postponement unconsented)

end Aquinas.CausalResponsibilityAndTheTimeOfRestitutionDisputed
