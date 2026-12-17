import Scholasticism.Aquinas.AnOccasionOfScandalAnOptionalCounselAndTheDemandsOfPublicOfficeDisputed

namespace Aquinas.TheImpairedStateAndTheAntecedentKnowledgeThatChangesAttributionDisputed

/-- II-II.150.1, arg. 1. The objection requires an opposed vice but finds no named one. To infer that a fault lacks any contrary from the absence of a word would require all contraries to receive separate names. -/
theorem absence_of_a_name_for_an_opposite_does_not_imply_absence_of_a_contrary_disposition
    {V : Type}
    (named : V → Prop)
    (contrary : V → V → Prop)
    (vice unnamed : V)
    (opposition : contrary vice unnamed)
    (gap : ¬ named unnamed) :
    ¬ (∀ v, contrary vice v → named v) := fun h => gap (h unnamed opposition)

/-- II-II.150.1, arg. 2. The objection invokes voluntariness and focuses on the resulting loss of reason. The resulting state and the earlier choice can have different relations to will. -/
theorem an_agent_may_choose_an_antecedent_act_although_the_consequent_impairment_is_unwanted
    {A : Type}
    (chosen : A → Prop)
    (leadsTo : A → A → Prop)
    (prior impairment : A)
    (voluntary : chosen prior)
    (unwanted : ¬ chosen impairment)
    (sequence : leadsTo prior impairment) :
    leadsTo prior impairment ∧ prior ≠ impairment := ⟨sequence,fun h => unwanted (h ▸ voluntary)⟩

/-- II-II.150.1, arg. 3. The objection would ascribe fault to anyone whose invitation contributes to the outcome. Its inference depends on treating all contributions as culpable irrespective of what was known or negligently unknown. -/
theorem the_unrestricted_imputation_of_anothers_impairment_to_an_invitation_requires_a_further_premise_about_the_inviters_responsibility
    {A : Type}
    (contributes culpableInvitation : A → Prop)
    (invitation : A)
    (cause : contributes invitation)
    (total : ∀ a, contributes a → culpableInvitation a) :
    culpableInvitation invitation := total invitation cause

/-- II-II.150.1, arg. 4. The objection reads Gregory’s counsel of forbearance as evidence against fault. The earlier treatment of correction instead tests the remedy by amendment. An ill-suited correction can lack obligation for that reason. -/
theorem deferring_a_correction_that_would_worsen_the_fault_does_not_show_that_there_was_no_fault
    {A : Type}
    (worsens promotesAmendment requiredRemedy : A → Prop)
    (correction : A)
    (forecast : worsens correction)
    (effect : ∀ a, worsens a → ¬ promotesAmendment a)
    (purpose : ∀ a, requiredRemedy a → promotesAmendment a) :
    ¬ requiredRemedy correction := Aquinas.CharityAndCorrection.a_remedy_likely_to_worsen_the_fault_fails_its_own_end worsens promotesAmendment requiredRemedy correction forecast effect purpose

/-- II-II.150.1, s. c.. The contrary cites Romans 13. To read the prohibition alongside Genesis 9 Aquinas distinguishes an unintended consequence from the culpable act by which it can also arise. The prior proof gives a case where outcome alone fails. -/
theorem the_prohibition_in_romans_thirteen_can_concern_a_knowing_choice_while_an_unforeseen_state_lacks_that_ground_of_fault
    {A : Type}
    (impaired knowinglyOrNegligentlyCaused culpable : A → Prop)
    (unforeseen : A)
    (outcome : impaired unforeseen)
    (innocence : ¬ knowinglyOrNegligentlyCaused unforeseen)
    (criterion : ∀ a, culpable a → knowinglyOrNegligentlyCaused a) :
    ∃ a, impaired a ∧ ¬ culpable a := Aquinas.IntoxicationAndResponsibility.unforeseen_intoxication_can_diverge_from_a_culpable_choice impaired knowinglyOrNegligentlyCaused culpable unforeseen outcome innocence criterion

/-- II-II.150.1, ad 1. The reply explains that a rare disposition or species may lack a customary name. Aquinas connects the opposite in question to the general notion of insensibility. A dedicated name is unnecessary for identification under that broader category. -/
theorem aristotles_rare_opposite_can_lack_a_standard_name_and_still_exemplify_a_defect_of_measure
    {V : Type}
    (underInsensibility lacksDistinctName defectOfMeasure : V → Prop)
    (opposite : V)
    (category : underInsensibility opposite)
    (unnamed : lacksDistinctName opposite)
    (principle : ∀ v, underInsensibility v → defectOfMeasure v) :
    ∃ v, lacksDistinctName v ∧ defectOfMeasure v := ⟨opposite,unnamed,principle opposite category⟩

/-- II-II.150.1, ad 2. Aquinas locates the fault in the freely chosen excess and allows the ensuing disability itself to be involuntary. These two predicates can be borne by different members of the causal sequence. -/
theorem failure_to_choose_the_consequent_state_does_not_remove_a_voluntary_disorder_of_the_antecedent_act
    {A : Type}
    (chosen disordered : A → Prop)
    (antecedent consequent : A)
    (prior : chosen antecedent ∧ disordered antecedent)
    (effect : ¬ chosen consequent) :
    chosen antecedent ∧ disordered antecedent ∧ antecedent ≠ consequent := ⟨prior.1,prior.2,fun h => effect (h ▸ prior.1)⟩

/-- II-II.150.1, ad 3. The reply distinguishes awareness of the strength of the drink from knowledge of the particular person’s condition. Lack of the relevant knowledge can remove the proposed ground of blame in either distinct role, under the assumed absence of negligence. -/
theorem the_knowledge_relevant_to_responsibility_can_differ_between_the_drinker_and_the_person_who_issued_an_invitation
    {P : Type}
    (relevantKnowledge lacksExcuse : P → Prop)
    (receiver inviter : P)
    (receiverUnaware : ¬ relevantKnowledge receiver)
    (inviterUnaware : ¬ relevantKnowledge inviter)
    (criterion : ∀ p, lacksExcuse p → relevantKnowledge p) :
    ¬ lacksExcuse receiver ∧ ¬ lacksExcuse inviter := ⟨fun h => receiverUnaware (criterion receiver h),fun h => inviterUnaware (criterion inviter h)⟩

/-- II-II.150.1, ad 4. The reply recalls Augustine’s letter to Aurelius preferring teaching and admonition in dealing with a widespread failing. The prior account of forbearance excludes any corrective act foreseeably defeating its purpose without denying that instruction may be appropriate. -/
theorem augustines_preference_for_instructing_an_erring_multitude_fits_the_measure_of_correction_by_its_end
    {A : Type}
    (worsens fit obligatory : A → Prop)
    (proposed : A)
    (forecast : worsens proposed)
    (incompatible : ∀ a, worsens a → ¬ fit a)
    (measure : ∀ a, obligatory a → fit a) :
    ¬ obligatory proposed := deferring_a_correction_that_would_worsen_the_fault_does_not_show_that_there_was_no_fault worsens fit obligatory proposed forecast incompatible measure

/-- II-II.150.2, arg. 1. The objection reads Augustine on repeated impairment in terms of a bare circumstance of frequency. Aquinas’s reply gives repetition an evidential role concerning awareness. Repeated occurrence as such and knowledge must be distinguished. -/
theorem repetition_alone_supplies_no_criterion_for_reclassifying_a_case_if_what_the_agent_knows_and_wills_is_held_fixed
    {A : Type}
    (frequent known : A → Prop)
    (typeOfEpisode : A)
    (repetition : frequent typeOfEpisode)
    (gap : ¬ known typeOfEpisode) :
    ¬ (∀ a, frequent a → known a) := fun h => gap (h typeOfEpisode repetition)

/-- II-II.150.2, arg. 2. The objection invokes the Augustinian passage on minor faults of excess. The distinction between a failure of measure and the surrender of a due end already blocks an inference from every such case to one common gravity. -/
theorem the_general_category_of_excess_does_not_by_itself_identify_a_willingness_to_lose_rational_control
    {A : Type}
    (excessive acceptsLossOfEnd : A → Prop)
    (smaller : A)
    (excess : excessive smaller)
    (endIntact : ¬ acceptsLossOfEnd smaller) :
    ¬ (∀ a, excessive a → acceptsLossOfEnd a) := Aquinas.GluttonyAndMeasure.a_defect_in_the_use_of_means_differs_from_abandoning_the_due_end excessive acceptsLossOfEnd smaller excess endIntact

/-- II-II.150.2, arg. 3. The objector supplies a purported medical purpose as a counterexample. The inference would need both the legitimacy of the end and the necessity of the specifically disabling effect, which the reply distinguishes. -/
theorem the_historical_therapeutic_objection_needs_to_show_that_the_disabling_effect_is_required_for_the_intended_end
    {A : Type}
    (servesAim disables : A → Prop)
    (alternative : A)
    (effective : servesAim alternative)
    (distinct : ¬ disables alternative) :
    ¬ (∀ a, servesAim a → disables a) := fun h => distinct (h alternative effective)

inductive Antecedent where
  | unsuspectedWithoutNegligence | recognizesExcessOnly | knowinglyAcceptsImpairment
  deriving DecidableEq

inductive Judgment where
  | excusable | venial | mortal
  deriving DecidableEq

def byAntecedent : Antecedent → Judgment
  | .unsuspectedWithoutNegligence => .excusable
  | .recognizesExcessOnly => .venial
  | .knowinglyAcceptsImpairment => .mortal

theorem aquinass_three_epistemic_cases_distinguish_surprise_awareness_of_excess_and_deliberately_accepted_impairment : ∀ a : Antecedent, byAntecedent a = .mortal ↔ a = .knowinglyAcceptsImpairment := by
  intro a
  cases a <;> decide

/-- II-II.150.2, ad 1. The reply takes repeated prior experience of strength and individual susceptibility as evidence of foreknowledge. On that explicit evidential premise and an additional premise of voluntary acceptance, the loss in the resulting act is knowingly accepted. -/
theorem repeated_experience_bears_on_aquinass_judgment_through_the_knowledge_it_is_assumed_to_supply
    {P : Type}
    (repeatedExperience foreknows stillChooses knowinglyAccepts : P → Prop)
    (person : P)
    (experience : repeatedExperience person)
    (evidential : ∀ p, repeatedExperience p → foreknows p)
    (willing : stillChooses person)
    (attribution : ∀ p, foreknows p → stillChooses p → knowinglyAccepts p) :
    knowinglyAccepts person := attribution person (evidential person experience) willing

/-- II-II.150.2, ad 2. Aquinas reads Augustine’s Confessions as distinguishing a fault of excess from choosing the impairment of reason itself. The previous argument applies to the narrower case where both the knowledge and preference are present. -/
theorem the_case_of_known_deliberate_impairment_meets_a_ground_for_gravity_that_does_not_apply_to_every_lesser_excess
    {A : Type}
    (knowinglyPrefers voluntarilyDisables graveByChoice : A → Prop)
    (act : A)
    (choice : knowinglyPrefers act)
    (loss : ∀ a, knowinglyPrefers a → voluntarilyDisables a)
    (gravity : ∀ a, voluntarilyDisables a → graveByChoice a) :
    graveByChoice act := Aquinas.IntoxicationAndResponsibility.choosing_known_impairment_has_a_different_moral_description_from_unforeseen_loss knowinglyPrefers voluntarilyDisables graveByChoice act choice loss gravity

/-- II-II.150.2, ad 3. Aquinas answers the therapeutic objection by distinguishing suitability to a particular case from necessity of the disabling effect. A model with one alternative achieving the purpose without that effect establishes the relevant logical limit of the defense. -/
theorem relative_fitness_for_a_person_and_the_necessity_of_a_particular_side_effect_are_two_separate_questions
    {A : Type}
    (servesAim disables : A → Prop)
    (alternative : A)
    (works : servesAim alternative)
    (absent : ¬ disables alternative) :
    ¬ (∀ a, servesAim a → disables a) := the_historical_therapeutic_objection_needs_to_show_that_the_disabling_effect_is_required_for_the_intended_end servesAim disables alternative works absent

end Aquinas.TheImpairedStateAndTheAntecedentKnowledgeThatChangesAttributionDisputed
