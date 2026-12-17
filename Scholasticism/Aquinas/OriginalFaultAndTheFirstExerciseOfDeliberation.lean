import Scholasticism.Aquinas.TheFirstMovementAndTheCondemnationNamedInRomans

namespace Aquinas.OriginalFaultAndTheFirstExerciseOfDeliberation

/-- I-II.89.6, arg. 1. The objection makes the relation from a venial to a later mortal act a necessary temporal sequence. -/
theorem a_never_absent_prior_disposition_would_supply_an_earlier_lesser_fault_only_if_disposition_in_this_case_were_necessary
    {T : Type}
    (decisive : T)
    (original lesser mortal : T → Prop)
    (before : T → T → Prop)
    (remains : ∀ t, before t decisive → original t)
    (needed : ∃ t, before t decisive ∧ lesser t ∧ ¬ mortal t) :
    ∃ t, original t ∧ lesser t ∧ ¬ mortal t := by
  obtain ⟨t,b,l,n⟩ := needed
  exact ⟨t,remains _ b,l,n⟩

/-- I-II.89.6, ad 1. Aquinas contrasts exertion in relation to fever with the necessary preparation for a form assumed in the example of fire. -/
theorem a_disposition_that_sometimes_precedes_an_effect_does_not_establish_a_necessary_antecedent_for_every_instance
    {P : Type}
    (first other : P)
    (exerted fever : P → Prop)
    (oneCase : exerted first ∧ fever first)
    (otherCase : fever other ∧ ¬ exerted other) :
    (∃ p, exerted p ∧ fever p) ∧ ¬ (∀ p, fever p → exerted p) := ⟨⟨_,oneCase⟩,fun h => otherCase.2 (h _ otherCase.1)⟩

/-- I-II.89.6, arg. 2. The objection appeals to one grave choice occurring without another. That asserts independence of particular kinds of acts. -/
theorem two_distinct_grave_choices_can_be_independent_without_settling_when_a_person_first_becomes_capable_of_any_lesser_choice
    {P : Type}
    (agent : P)
    (firstWrong secondWrong : P → Prop)
    (facts : firstWrong agent ∧ ¬ secondWrong agent) :
    ¬ (∀ p, firstWrong p → secondWrong p) := fun h => facts.2 (h _ facts.1)

/-- I-II.89.6, ad 2. The reply makes capacity to use reason a necessary premise for a personal fault. An inherited condition is consistent with absence of this capacity. -/
theorem inability_to_exercise_reason_excludes_an_imputable_lesser_act_even_when_its_kind_differs_from_every_grave_act
    {P : Type}
    (child : P)
    (reason lesserPersonal inherited : P → Prop)
    (beforeDiscretion : ¬ reason child)
    (imputation : ∀ p, lesserPersonal p → reason p)
    (inheritedCondition : inherited child) :
    (inherited child ∧ ¬ lesserPersonal child) ∧ ¬ (∀ p, inherited p → lesserPersonal p) := by
  have n := fun h => beforeDiscretion (imputation _ h)
  exact ⟨⟨inheritedCondition,n⟩,fun h => n (h _ inheritedCondition)⟩

/-- I-II.89.6, arg. 3. The example envisages a period after discretion in which an agent refrains from other grave acts. A distinct condition about omission is required for its inference. -/
theorem the_short_interval_proposed_in_the_objection_requires_the_absence_of_omission_as_well_as_absence_of_other_grave_choices
    {T : Type}
    (interval : T)
    (positiveMortal omission lesser original : T → Prop)
    (waiting : ¬ positiveMortal interval)
    (extra : ¬ omission interval)
    (action : lesser interval ∧ original interval) :
    (lesser interval ∧ original interval) ∧ ¬ (positiveMortal interval ∨ omission interval) := ⟨action,fun h => h.elim waiting extra⟩

/-- I-II.89.6, ad 3. Zechariah 1:3 supplies the precept of turning to God. Aquinas adds a judgment about when its positive performance first becomes due and distinguishes an omission at that time from other grave acts. -/
theorem the_first_due_act_of_conversion_is_subject_to_an_affirmative_precept_at_the_time_discretion_makes_it_possible
    {T : Type}
    (first : T)
    (capable due turns omission otherGrave : T → Prop)
    (discretion : capable first)
    (firstTime : ∀ t, capable t → due t)
    (delay : ¬ turns first)
    (obligation : ∀ t, due t → ¬ turns t → omission t)
    (refrains : ¬ otherGrave first) :
    (omission first ∧ ¬ otherGrave first) ∧ ¬ (∀ t, ¬ otherGrave t → ¬ omission t) := by
  have o := obligation _ (firstTime _ discretion) delay
  exact ⟨⟨o,refrains⟩,fun h => h _ refrains o⟩

/-- I-II.89.6, s. c.. The counterargument assumes its stated alternatives for the case being tested, the absence of sensible penalty in the first, and grave fault as a condition of the second. The theological premises are explicit. -/
theorem the_two_destinations_in_the_counterargument_leave_no_place_for_the_proposed_mixed_case_under_the_assumed_penal_descriptions
    {P : Type}
    (person : P)
    (firstPlace secondPlace sensible grave : P → Prop)
    (division : firstPlace person ∨ secondPlace person)
    (privation : ∀ p, firstPlace p → ¬ sensible p)
    (admission : ∀ p, secondPlace p → grave p) :
    ¬ (sensible person ∧ ¬ grave person) := fun h => division.elim (fun f => privation _ f h.1) (fun s => h.2 (admission _ s))

/-- I-II.89.6, co.. Before discretion there is no imputable personal act. With discretion the person either directs the self to its end and receives remission by grace or culpably omits that first due act. -/
theorem combining_the_two_ages_with_the_first_deliberation_and_grace_excludes_an_original_and_venial_only_case_on_aquinass_premises
    {P : Type}
    (person : P)
    (capable lesser directed omission original remitted mortal : P → Prop)
    (stages : ¬ capable person ∨ capable person)
    (childhood : ∀ p, ¬ capable p → ¬ lesser p)
    (firstDecision : ∀ p, capable p → directed p ∨ omission p)
    (culpability : ∀ p, omission p → mortal p)
    (grace : ∀ p, directed p → remitted p)
    (release : ∀ p, remitted p → ¬ original p) :
    ¬ (lesser person ∧ original person ∧ ¬ mortal person) := by
  intro h
  rcases stages with young | discerns
  · exact childhood _ young h.1
  · have two : directed person ∨ mortal person := (firstDecision _ discerns).elim Or.inl (fun o => Or.inr (culpability _ o))
    exact Aquinas.MoralVenialEffects.first_deliberation_leaves_no_case_of_venial_and_original_fault_alone directed remitted mortal original person two grace release h.2

end Aquinas.OriginalFaultAndTheFirstExerciseOfDeliberation
