import Scholasticism.Aquinas.OccasionsOfPassionPersonalChoiceAndTheNeedForHelpDisputed

namespace Aquinas.KnowledgeHabitAndTheDifferentMeasuresOfAContinuingPassionDisputed

/-- II-II.156.3, arg. 1. The objection compares knowing opposition to conscience with an intemperate person’s wrong estimate. Antecedent involuntary ignorance can excuse under the earlier theory. The objection still needs that sort of ignorance in the habitual case. -/
theorem lukes_servant_example_needs_the_same_explanation_of_ignorance_before_comparing_two_choices
    {A : Type}
    (causalIgnorance whollyInvoluntary voluntary culpable : A → Prop)
    (caseAtIssue : A)
    (defect : causalIgnorance caseAtIssue)
    (cause : ∀ a, causalIgnorance a → whollyInvoluntary a)
    (loss : ∀ a, whollyInvoluntary a → ¬ voluntary a)
    (agency : ∀ a, culpable a → voluntary a) :
    ¬ culpable caseAtIssue := Aquinas.MoralIgnorance.involuntary_causal_ignorance_can_excuse_entirely causalIgnorance whollyInvoluntary voluntary culpable caseAtIssue defect cause loss agency

/-- II-II.156.3, arg. 2. The objection observes that the incontinent person already knows something of what is right and argues that admonition would be useless. A remedy combining encouragement and actual resistance can differ from providing further information alone. -/
theorem inability_to_correct_a_choice_by_information_alone_does_not_make_every_kind_of_correction_futile
    {P : Type}
    (knows correctedByInformation benefitsFromSupport : P → Prop)
    (person : P)
    (knowledge : knows person)
    (information : ¬ correctedByInformation person)
    (support : benefitsFromSupport person) :
    knows person ∧ ¬ (∀ p, ¬ correctedByInformation p → ¬ benefitsFromSupport p) := ⟨knowledge,fun h => h person information support⟩

/-- II-II.156.3, arg. 3. The objector infers greater guilt from a strong appetite. Aquinas distinguishes sensory pressure from the intensity with which the person chooses the end. Opposite comparative judgments on those dimensions are consistent. -/
theorem greater_sensory_intensity_in_one_agent_leaves_open_a_more_settled_will_in_another
    {P : Type}
    (strongerSensory moreSettledChoice : P → P → Prop)
    (impulsive habitual : P)
    (appetite : strongerSensory impulsive habitual)
    (voluntaryOrder : ¬ moreSettledChoice impulsive habitual) :
    ¬ (∀ p q, strongerSensory p q → moreSettledChoice p q) := fun h => voluntaryOrder (h impulsive habitual appetite)

/-- II-II.156.3, s. c.. The contrary reads Aristotle on repentance and Augustine on impenitence. Given that the habitual choice persists once the passion has passed, Aquinas’s measure ranks that disposition as graver on this ground. -/
theorem the_comparison_by_impenitence_depends_on_the_stability_of_the_wrongly_chosen_end
    {A : Type}
    (moreSettled graverDisposition : A → A → Prop)
    (habitual transient : A)
    (aristotle : moreSettled habitual transient)
    (augustinianMeasure : ∀ a b, moreSettled a b → graverDisposition a b) :
    graverDisposition habitual transient := Aquinas.IncontinenceAndDeliberation.a_settled_choice_can_mark_a_graver_disposition_than_a_passing_impulse moreSettled graverDisposition habitual transient aristotle augustinianMeasure

/-- II-II.156.3, ad 1. Aquinas distinguishes the duration and object of the two errors. The incontinent case is mistaken about the immediate choice while retaining a sound judgment about the end. The contrary habitual case persists and includes a mistake about the end itself. -/
theorem a_mistake_about_what_to_do_now_can_preserve_the_end_which_a_habitual_mistake_itself_corrupts
    {A : Type}
    (wrongParticular correctEnd prolonged : A → Prop)
    (impulsive habitual : A)
    (transient : wrongParticular impulsive ∧ correctEnd impulsive ∧ ¬ prolonged impulsive)
    (settled : ¬ correctEnd habitual ∧ prolonged habitual) :
    (correctEnd impulsive ∧ ¬ correctEnd habitual) ∧ (¬ prolonged impulsive ∧ prolonged habitual) ∧ wrongParticular impulsive := ⟨⟨transient.2.1,settled.1⟩,⟨transient.2.2,settled.2⟩,transient.1⟩

/-- II-II.156.3, ad 2. Aquinas joins internal help of grace to external correction. In his comparison the entrenched habit adds a second impediment to a false estimate of the end, whereas a passing passion can subside. Both impediments in the habitual case need to be addressed on these premises. -/
theorem recovering_from_a_habitually_mistaken_end_needs_more_than_identifying_a_passing_mistake_about_a_means
    {P : Type}
    (recovered correctsEnd overcomesHabit : P → Prop)
    (person : P)
    (restorationOfJudgment : ∀ p, recovered p → correctsEnd p)
    (unsettledHabit : ∀ p, recovered p → overcomesHabit p)
    (remaining : ¬ correctsEnd person ∨ ¬ overcomesHabit person) :
    ¬ recovered person := fun h => remaining.elim (fun e => e (restorationOfJudgment person h)) (fun e => e (unsettledHabit person h))

/-- II-II.156.3, ad 3. Aquinas ascribes the stronger chosen desire to the intemperate person and allows a stronger sensory impulse in the incontinent person. The earlier distinction of antecedent pressure and consequent expression clarifies their different weight. -/
theorem the_intensity_of_passion_can_mitigate_control_or_manifest_an_intense_choice_according_to_its_order
    {A : Type}
    (diminishes manifests mitigates indicates : A → Prop)
    (earlier later : A)
    (pressure : diminishes earlier)
    (choice : manifests later)
    (control : ∀ a, diminishes a → mitigates a)
    (expression : ∀ a, manifests a → indicates a) :
    mitigates earlier ∧ indicates later := Aquinas.MoralWeakness.the_order_of_passion_to_choice_changes_its_significance diminishes manifests mitigates indicates earlier later pressure choice control expression

/-- II-II.156.4, arg. 1. The objection compares Aristotle’s allowances for overpowering passions with a saying attributed to Heraclitus. Aquinas distinguishes sustained difficulty from a single moment of pressure. A higher peak need not give a higher cumulative burden. -/
theorem a_general_claim_that_one_passion_is_harder_to_resist_needs_a_time_scale
    {P : Type}
    (higherPeak greaterTotal : P → P → Prop)
    (anger desire : P)
    (peak : higherPeak anger desire)
    (duration : ¬ greaterTotal anger desire) :
    ¬ (∀ a b, higherPeak a b → greaterTotal a b) := fun h => duration (h anger desire peak)

/-- II-II.156.4, arg. 2. The objection appeals to complete loss of rational judgment. The earlier excuse requires an unwilled total loss that removes voluntariness. Mere dissonance between a passion and reason does not in itself establish those conditions. -/
theorem speaking_of_a_passion_as_without_reason_does_not_in_itself_satisfy_the_premises_for_total_excuse
    {A : Type}
    (unwilled totalLoss whollyInvoluntary voluntary culpable : A → Prop)
    (act : A)
    (origin : unwilled act)
    (suspension : totalLoss act)
    (effect : ∀ a, unwilled a → totalLoss a → whollyInvoluntary a)
    (control : ∀ a, whollyInvoluntary a → ¬ voluntary a)
    (agency : ∀ a, culpable a → voluntary a) :
    ¬ culpable act := Aquinas.MoralWeakness.unwilled_total_loss_of_reason_excuses unwilled totalLoss whollyInvoluntary voluntary culpable act origin suspension effect control agency

/-- II-II.156.4, arg. 3. The objector points to a more serious injury that may follow anger. The order of resulting harm and the author’s order of appetite can run in opposite directions. -/
theorem a_comparison_by_the_injury_done_in_the_resulting_act_does_not_automatically_rank_the_passions_themselves
    {A : Type}
    (graverByPassion graverByHarm : A → A → Prop)
    (desire anger : A)
    (passion : graverByPassion desire anger)
    (consequence : graverByHarm anger desire)
    (asymmetry : ∀ a b, graverByHarm a b → ¬ graverByHarm b a) :
    ¬ (∀ a b, graverByPassion a b → graverByHarm a b) := Aquinas.IncontinenceAndDeliberation.passion_and_resulting_harm_can_reverse_a_comparison_of_incontinence graverByPassion graverByHarm desire anger passion consequence asymmetry

/-- II-II.156.4, s. c.. The contrary cites the Ethics on the comparative disorder of the passions. Aquinas later gives independent weight to the injury that results. The conjunction of these qualified comparisons entails that they are distinct measures. -/
theorem the_aristotelian_comparison_of_disgrace_by_passion_leaves_room_for_greater_harm_from_anger
    {A : Type}
    (byPassion byHarm : A → A → Prop)
    (desire anger : A)
    (aristotle : byPassion desire anger)
    (concreteHarm : byHarm anger desire)
    (asymmetry : ∀ a b, byHarm a b → ¬ byHarm b a) :
    ¬ (∀ a b, byPassion a b → byHarm a b) := Aquinas.IncontinenceAndDeliberation.passion_and_resulting_harm_can_reverse_a_comparison_of_incontinence byPassion byHarm desire anger aristotle concreteHarm asymmetry

theorem a_short_sharp_impulse_and_a_milder_sustained_pressure_can_reverse_the_peak_and_total_rankings :
    (4 : Nat) > 2 ∧ (2 + 2 + 2 : Nat) > 4 + 0 + 0 := by decide

/-- II-II.156.4, ad 2. Aquinas explains that without reason can describe how the passion arises without implying complete suspension of the person’s rational faculty. A person can retain judgment while a passion has no rational ground. -/
theorem a_passion_with_no_rational_ground_need_not_destroy_the_capacity_for_judgment
    {A : Type}
    (arisesFromReason retainsJudgment : A → Prop)
    (episode : A)
    (passion : ¬ arisesFromReason episode)
    (faculty : retainsJudgment episode) :
    ¬ (∀ a, ¬ arisesFromReason a → ¬ retainsJudgment a) := fun h => h episode passion faculty

/-- II-II.156.4, ad 3. Aquinas accepts the point under its specified measure. The greater harm to a neighbor remains significant even though a comparison by disorder of appetite can give a different result. -/
theorem the_objection_about_injury_succeeds_for_the_comparison_by_consequences
    {A : Type}
    (byPassion byHarm : A → A → Prop)
    (desire anger : A)
    (passion : byPassion desire anger)
    (consequence : byHarm anger desire)
    (asymmetric : ∀ a b, byHarm a b → ¬ byHarm b a) :
    byPassion desire anger ∧ byHarm anger desire ∧ ¬ byHarm desire anger := ⟨passion,consequence,asymmetric anger desire consequence⟩

end Aquinas.KnowledgeHabitAndTheDifferentMeasuresOfAContinuingPassionDisputed
