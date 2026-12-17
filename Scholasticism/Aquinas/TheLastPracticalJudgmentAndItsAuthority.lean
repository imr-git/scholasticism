import Scholasticism.Aquinas.CulpableIgnoranceAndTheGovernanceOfDelight

namespace Aquinas.TheLastPracticalJudgmentAndItsAuthority

/-- I-II.74.7, arg. 1. The objection opposes appetite to the apprehensive faculty and takes consent to be an appetitive act. -/
theorem locating_consent_in_appetite_excludes_rational_attribution_only_if_the_two_attributions_are_mutually_exclusive
    {A : Type}
    (choice : A)
    (assent appetitive rational : A → Prop)
    (consent : assent choice)
    (willing : ∀ a, assent a → appetitive a)
    (separation : ∀ a, appetitive a → ¬ rational a) :
    ¬ rational choice := separation _ (willing _ consent)

/-- I-II.74.7, ad 1. The appetite assents following rational deliberation. The same consent is thus attributed under two causal descriptions. -/
theorem a_willing_that_terminates_in_what_reason_has_judged_can_be_attributed_to_both_will_and_reason
    {A : Type}
    (choice : A)
    (tendsToJudged followsDeliberation ofWill ofReason : A → Prop)
    (caseOfChoice : tendsToJudged choice ∧ followsDeliberation choice)
    (appetitive : ∀ a, tendsToJudged a → ofWill a)
    (directive : ∀ a, followsDeliberation a → ofReason a) :
    (ofWill choice ∧ ofReason choice) ∧ ¬ (∀ a, ofWill a → ¬ ofReason a) := by
  have w := appetitive _ caseOfChoice.1
  have r := directive _ caseOfChoice.2
  exact ⟨⟨w,r⟩,fun all => all _ w r⟩

/-- I-II.74.7, arg. 2. The objector uses an instance in which an agent agrees to act without thinking of divine things. -/
theorem the_absence_of_an_explicit_thought_of_divine_law_would_exclude_higher_reason_only_if_every_consent_under_its_office_required_that_thought
    {A : Type}
    (decision : A)
    (explicitlyConsiders attributedToHigher : A → Prop)
    (silence : ¬ explicitlyConsiders decision)
    (proposed : ∀ a, attributedToHigher a → explicitlyConsiders a) :
    ¬ attributedToHigher decision := fun h => silence (proposed _ h)

/-- I-II.74.7, ad 2. In considering divine law the agent can disregard it. In omitting its consideration the agent can neglect the use of the rule. The second case does not require an explicit thought of the measure. -/
theorem active_disregard_after_consideration_and_culpable_omission_of_consideration_can_both_leave_a_deliberate_deed_unrestrained
    {A : Type}
    (contempt neglect : A)
    (considers letsPass responsible : A → Prop)
    (attended : considers contempt ∧ letsPass contempt)
    (missed : ¬ considers neglect ∧ letsPass neglect)
    (duty : ∀ a, letsPass a → responsible a) :
    (responsible contempt ∧ responsible neglect) ∧ ¬ (∀ a, responsible a → considers a) := by
  have n := duty _ missed.2
  exact ⟨⟨duty _ attended.2,n⟩,fun all => missed.1 (all _ n)⟩

/-- I-II.74.7, arg. 3. The inference depends on making an interior precursor and an outwardly executable decision equivalent for practical jurisdiction. -/
theorem the_lower_offices_judgment_of_delectation_would_transfer_to_the_final_deed_only_if_the_two_were_under_its_jurisdiction_in_the_same_way
    {A : Type}
    (delight deed : A)
    (subjectToLaw lowerMayFinalize : A → Prop)
    (regulated : subjectToLaw delight ∧ subjectToLaw deed)
    (preliminary : lowerMayFinalize delight)
    (transfer : ∀ a b, subjectToLaw a → subjectToLaw b → lowerMayFinalize a → lowerMayFinalize b) :
    lowerMayFinalize deed := transfer _ _ regulated.1 regulated.2 preliminary

/-- I-II.74.7, ad 3. The same kind of interior object admits judgments at two levels. Continued assent after consultation of the divine standard engages the higher office. -/
theorem a_delight_first_accepted_under_a_temporal_consideration_can_later_be_assented_to_after_a_higher_rule_has_been_considered
    {A : Type}
    (preliminary sustained : A)
    (aboutDelight temporal higherConsidered continues higherAssent : A → Prop)
    (earlier : aboutDelight preliminary ∧ temporal preliminary ∧ ¬ higherConsidered preliminary)
    (later : aboutDelight sustained ∧ higherConsidered sustained ∧ continues sustained)
    (office : ∀ a, higherConsidered a → continues a → higherAssent a) :
    (aboutDelight preliminary ∧ aboutDelight sustained ∧ higherAssent sustained) ∧ preliminary ≠ sustained := ⟨⟨earlier.1,later.1,office _ later.2.1 later.2.2⟩,fun eq => earlier.2.2 (eq ▸ later.2.1)⟩

/-- I-II.74.7, arg. 4. The objection uses an unpremeditated movement of a limb. It treats imagination acting before reason as parallel to lower reason judging without higher reason. -/
theorem a_sudden_imaginative_movement_can_precede_all_rational_deliberation_but_does_not_yet_exhibit_a_complete_lower_rational_judgment
    {A : Type}
    (movement : A)
    (causedByImage timeForDeliberation lowerJudgment : A → Prop)
    (surprise : causedByImage movement ∧ ¬ timeForDeliberation movement)
    (needTime : ∀ a, lowerJudgment a → timeForDeliberation a) :
    causedByImage movement ∧ ¬ lowerJudgment movement := ⟨surprise.1,fun h => surprise.2 (needTime _ h)⟩

/-- I-II.74.7, ad 4. Aquinas distinguishes a sudden image from the duration required by rational deliberation. The relevant opportunity can ground an omission if the deed is allowed to pass. -/
theorem the_time_required_for_lower_deliberation_can_already_give_the_higher_judgment_an_opportunity_to_intervene
    {A : Type}
    (decision : A)
    (lowerDeliberates timeAvailable canIntervene allows imputable : A → Prop)
    (choice : lowerDeliberates decision ∧ allows decision)
    (duration : ∀ a, lowerDeliberates a → timeAvailable a)
    (opportunity : ∀ a, timeAvailable a → canIntervene a)
    (omission : ∀ a, canIntervene a → allows a → imputable a) :
    canIntervene decision ∧ imputable decision := by
  have c := opportunity _ (duration _ choice.1)
  exact ⟨c,omission _ c choice.2⟩

/-- I-II.74.7, s. c.. Augustine’s analogy turns on a conditional resolution to do the deed. The bodily fulfillment need not yet occur for this decision to be present. -/
theorem the_handing_on_of_the_forbidden_fruit_figures_a_decision_for_external_execution_if_the_occasion_arises
    {A : Type}
    (decision : A)
    (resolvesIfAble occurs higherConsent : A → Prop)
    (choice : resolvesIfAble decision ∧ ¬ occurs decision)
    (figuralReading : ∀ a, resolvesIfAble a → higherConsent a) :
    (higherConsent decision ∧ ¬ occurs decision) ∧ ¬ (∀ a, higherConsent a → occurs a) := by
  have h := figuralReading _ choice.1
  exact ⟨⟨h,choice.2⟩,fun all => choice.2 (all _ h)⟩

/-- I-II.74.7, co.. A reviewable judgment remains open while a higher standard can still decide the question. As created reason is subordinate to divine law, final consent to the deed falls under higher reason. The higher office can also examine a preliminary delight. -/
theorem the_last_practical_consent_belongs_to_the_judgment_of_the_higher_rule_even_though_the_lower_office_can_judge_a_precursor
    {A : Type}
    (deed delight : A)
    (consent last higher lower : A → Prop)
    (choice : consent deed)
    (finality : ∀ a, consent a → last a)
    (hierarchy : ∀ a, last a → higher a)
    (preliminary : lower delight)
    (reviewable : ∀ a, lower a → higher a) :
    higher deed ∧ (lower delight ∧ higher delight) := ⟨Aquinas.MoralSinSubject.final_consent_calls_on_the_higher_rule consent last higher deed choice finality hierarchy,preliminary,reviewable _ preliminary⟩

end Aquinas.TheLastPracticalJudgmentAndItsAuthority
