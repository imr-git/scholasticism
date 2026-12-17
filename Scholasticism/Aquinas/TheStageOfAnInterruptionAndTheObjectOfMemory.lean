import Scholasticism.Aquinas.ThePortionsOfTheSignAndTheAssemblyRepresented

namespace Aquinas.TheStageOfAnInterruptionAndTheObjectOfMemory

/-- III.83.6, arg. 1. The objection invokes death or grave incapacity after the rite has begun. The earlier argument imposes reception upon the celebrant. Incapacity exposes the problem with requiring the same person to complete every celebration. -/
theorem the_ordinary_obligation_of_the_celebrant_to_receive_can_become_physically_impossible_for_that_same_person
    {P : Type}
    (priest : P)
    (consecrates offers calledToParticipate mustReceive canFinish : P → Prop)
    (celebration : consecrates priest)
    (sacrifice : ∀ p, consecrates p → offers p)
    (participation : ∀ p, offers p → calledToParticipate p)
    (norm : ∀ p, calledToParticipate p → mustReceive p)
    (incapacity : ¬ canFinish priest) :
    (mustReceive priest ∧ ¬ canFinish priest) ∧ ¬ (∀ p, mustReceive p → canFinish p) := by
  have duty := Aquinas.Tertia.the_celebrant_is_to_participate_in_the_offering_he_makes P priest consecrates offers calledToParticipate mustReceive celebration sacrifice participation norm
  exact ⟨⟨duty,incapacity⟩,fun h => incapacity (h _ duty)⟩

/-- III.83.6, ad 1. The cited Toledo decree treats real incapacity as a ground of substitution. Aquinas marks the difference between before and after consecration begins. The concluding restriction in the decree excludes a pretext for abandoning the office. -/
theorem a_genuine_interruption_after_consecration_has_begun_can_call_for_completion_by_another_priest_without_licensing_voluntary_abandonment
    {C : Type}
    (interrupted voluntary : C)
    (begun genuine substituteMayFinish abandonFreely : C → Prop)
    (start : begun interrupted)
    (impediment : genuine interrupted)
    (replacement : ∀ c, begun c → genuine c → substituteMayFinish c)
    (noExcuse : ¬ genuine voluntary)
    (limit : ∀ c, abandonFreely c → genuine c) :
    substituteMayFinish interrupted ∧ ¬ abandonFreely voluntary := ⟨replacement _ start impediment,fun h => noExcuse (limit _ h)⟩

/-- III.83.6, arg. 2. The objection presents two branches after remembrance of a personal impediment. Accepting both alleged characterizations would entail fault in either branch. The reply distinguishes the stage reached and the possibility of repentance. -/
theorem if_each_of_two_exhaustive_responses_to_a_newly_remembered_obstacle_were_sinful_the_priest_would_face_a_real_dilemma
    {A : Type}
    (act : A)
    (receives sinful : A → Prop)
    (affirmative : ∀ a, receives a → sinful a)
    (negative : ∀ a, ¬ receives a → sinful a) :
    sinful act := Classical.byCases (affirmative act) (negative act)

/-- III.83.6, ad 2. Aquinas prioritizes the completion of an initiated consecration. Before initiation he describes withdrawal as safer in certain cases, taking account of grave scandal. For guilt he also introduces repentance and a purpose of confession. -/
theorem a_remembered_obstacle_can_have_different_consequences_before_and_after_the_point_at_which_completion_of_the_rite_is_due
    {C : Type}
    (before after : C)
    (initiated remembers noScandal completionDue saferToStop : C → Prop)
    (stages : ¬ initiated before ∧ initiated after)
    (memory : remembers before ∧ remembers after)
    (quiet : noScandal before)
    (first : ∀ c, ¬ initiated c → remembers c → noScandal c → saferToStop c)
    (second : ∀ c, initiated c → remembers c → completionDue c) :
    (saferToStop before ∧ completionDue after) ∧ before ≠ after := ⟨⟨first _ stages.1 memory.1 quiet,second _ stages.2 memory.2⟩,fun eq => stages.1 (eq ▸ stages.2)⟩

/-- III.83.6, arg. 3. The objector treats the duty to receive and the duty to avoid seriously injuring a person as bearing on precisely the same act without qualification. -/
theorem an_ordinary_requirement_read_without_a_safety_exception_would_place_receipt_of_an_unsafe_gift_under_conflicting_obligations
    {C : Type}
    (danger : C)
    (hazardous mustReceive forbiddenToReceive : C → Prop)
    (hazard : hazardous danger)
    (protection : ∀ c, hazardous c → forbiddenToReceive c)
    (ordinary : mustReceive danger) :
    mustReceive danger ∧ forbiddenToReceive danger := ⟨ordinary,protection _ hazard⟩

/-- III.83.6, ad 3. The reply expressly protects both the celebrant and a second person. It separates completion of an offering from consuming or distributing the dangerous material. The model concerns those normative scopes. -/
theorem the_norm_of_completion_does_not_require_a_person_to_receive_or_to_pass_to_another_a_gift_known_to_be_dangerous
    {C : Type}
    (danger : C)
    (hazardous mayReceive mayGive completionPossible : C → Prop)
    (hazard : hazardous danger)
    (protection : ∀ c, hazardous c → ¬ mayReceive c ∧ ¬ mayGive c)
    (alternative : completionPossible danger) :
    (¬ mayReceive danger ∧ ¬ mayGive danger) ∧ ¬ (∀ c, completionPossible c → mayReceive c) := by
  have no := protection _ hazard
  exact ⟨no,fun h => no.1 (h _ alternative)⟩

/-- III.83.6, arg. 4. The objector groups absence of water and absence of wine. The difficulty assumes either missing element prevents a completed consecration of the chalice. -/
theorem treating_every_omission_in_the_chalice_as_a_missing_constitutive_element_would_make_every_such_omission_a_defect_in_the_whole_offering
    {C : Type}
    (caseOfOmission : C)
    (waterMissing wineMissing completeChalice entireOffering : C → Prop)
    (missing : waterMissing caseOfOmission ∨ wineMissing caseOfOmission)
    (indiscriminate : ∀ c, waterMissing c ∨ wineMissing c → ¬ completeChalice c)
    (twoSpecies : ∀ c, entireOffering c → completeChalice c) :
    ¬ entireOffering caseOfOmission := fun h => indiscriminate _ missing (twoSpecies _ h)

/-- III.83.6, ad 4. Aquinas reuses III.74.7 in deciding which defect requires repair to the sacramental act. An obligation can remain breached in a valid case. Wine, however, must have been present for the consecration of the chalice. -/
theorem neglecting_the_required_water_and_lacking_the_wine_needed_as_matter_have_different_consequences_for_validity
    {C : Type}
    (noWater noWine : C)
    (valid mixed required wine : C → Prop)
    (waterCase : valid noWater)
    (omission : ¬ mixed noWater)
    (norm : required noWater)
    (wineCase : ¬ wine noWine)
    (matter : ∀ c, valid c → wine c) :
    (required noWater ∧ ¬ (∀ c, valid c → mixed c)) ∧ ¬ valid noWine := ⟨Aquinas.TheDifferenceBetweenConsecrationParticipationAndItsSign.an_obligatory_mixture_can_be_omitted_in_a_valid_case_although_it_remains_obligatory noWater valid mixed required waterCase omission norm,fun h => wineCase (matter _ h)⟩

/-- III.83.6, arg. 5. The objection puts possible wrongful repetition alongside possible treatment of unconsecrated material as consecrated. Two scenarios fit the memory report while differing over whether the words were said. -/
theorem a_failure_to_recall_saying_the_words_leaves_two_possible_histories_if_recall_is_not_assumed_to_track_every_utterance
    {H : Type}
    (spoken omitted : H)
    (remembers said : H → Prop)
    (forgetfulness : ¬ remembers spoken ∧ ¬ remembers omitted)
    (histories : said spoken ∧ ¬ said omitted) :
    ¬ (∀ h, ¬ remembers h → ¬ said h) ∧ ¬ (∀ h, ¬ remembers h → said h) := ⟨fun all => all _ forgetfulness.1 histories.1,fun all => histories.2 (all _ forgetfulness.2)⟩

/-- III.83.6, ad 5. Aquinas draws on Aristotle’s account of memory as of a past event. Attending to the words and registering oneself as having spoken them are distinct. The practical treatment separately weighs a reliably established omission and whether the missing words were essential. -/
theorem attention_to_what_one_is_saying_does_not_entail_a_later_memory_of_having_said_it
    {E : Type}
    (act : E)
    (attendedContent said markedAsPast remembersSaying : E → Prop)
    (attention : attendedContent act)
    (speech : said act)
    (registration : ¬ markedAsPast act)
    (memory : ∀ e, remembersSaying e → markedAsPast e) :
    (attendedContent act ∧ said act ∧ ¬ remembersSaying act) ∧ ¬ (∀ e, ¬ remembersSaying e → ¬ said e) := by
  have no : ¬ remembersSaying act := fun h => registration (memory _ h)
  exact ⟨⟨attention,speech,no⟩,fun all => all _ no speech⟩

/-- III.83.6, arg. 6. The objection treats inability to complete the specified fraction and use of a single portion as an objection to the sufficiency of the Church’s norms. It relies on treating that detail as indispensable. -/
theorem an_accident_that_prevents_the_threefold_fraction_from_being_executed_as_prescribed_would_require_repetition_if_each_ceremonial_detail_were_essential
    {C : Type}
    (accident : C)
    (followsFraction complete : C → Prop)
    (impeded : ¬ followsFraction accident)
    (required : ∀ c, complete c → followsFraction c) :
    ¬ complete accident := fun h => impeded (required _ h)

/-- III.83.6, ad 6. The reply relates fraction and commingling to the mystical body as the water signifies the people. Ceremonial omission in the residue of a completed act need not make it necessary to repeat the sacrifice. -/
theorem a_failure_in_figuring_the_state_of_the_mystical_body_need_not_defeat_the_completed_sacrifice
    {C : Type}
    (accident : C)
    (completedEssential fullFigure repeatNecessary : C → Prop)
    (intact : completedEssential accident)
    (impeded : ¬ fullFigure accident)
    (repeatRule : ∀ c, repeatNecessary c → ¬ completedEssential c) :
    (¬ fullFigure accident ∧ ¬ repeatNecessary accident) ∧ ¬ (∀ c, ¬ fullFigure c → repeatNecessary c) := by
  have no : ¬ repeatNecessary accident := fun h => repeatRule _ h intact
  exact ⟨⟨impeded,no⟩,fun rescind => no (rescind _ impeded)⟩

/-- III.83.6, arg. 7. The objection lists accidents in which preventing what has occurred is no longer possible. Treating restoration as the sole response would exclude the further possibility of penance for negligence. -/
theorem an_irreversible_loss_would_preclude_any_fitting_response_only_if_the_only_response_were_full_restitution_of_the_original_state
    {C : Type}
    (loss : C)
    (restores fittingResponse : C → Prop)
    (irreversible : ¬ restores loss)
    (exclusive : ∀ c, fittingResponse c → restores c) :
    ¬ fittingResponse loss := fun h => irreversible (exclusive _ h)

/-- III.83.6, ad 7. The penitential texts quoted by Aquinas distinguish fault by excess and by illness, and also differentiations by personal office. He permits adjustment for circumstances. Numerical prescriptions are witnesses to this reasoning. -/
theorem the_same_external_mishap_can_receive_different_penitential_assessments_when_its_cause_differs
    {C : Type}
    (excess illness : C)
    (outcome penance : C → Nat)
    (sameOutcome : outcome excess = outcome illness)
    (excessSchedule : penance excess = 40)
    (illnessSchedule : penance illness = 7) :
    (penance excess ≠ penance illness) ∧ ¬ (∀ a b, outcome a = outcome b → penance a = penance b) := by
  have d : penance excess ≠ penance illness := by
    rw [excessSchedule,illnessSchedule]
    decide
  exact ⟨d,fun h => d (h _ _ sameOutcome)⟩

/-- III.83.6, s. c.. The counterauthority states a general principle of obligation. It restricts an apparent unqualified requirement to the domain of possibility. -/
theorem the_premise_that_the_church_does_not_command_the_impossible_excludes_a_duty_to_accomplish_a_physically_impossible_action
    {A : Type}
    (originalAction : A)
    (required possible : A → Prop)
    (precept : ∀ a, required a → possible a)
    (limit : ¬ possible originalAction) :
    ¬ required originalAction := fun h => limit (precept _ h)

/-- III.83.6, co.. Aquinas distinguishes prevention, later repair, and penance when negligence remains to be addressed. Where full repair is unavailable the earlier failure does not foreclose a later response. -/
theorem the_opportunity_for_prevention_precedes_a_defect_while_repair_or_penitence_addresses_an_event_already_past
    (warning defect response : Nat)
    (repairPossible negligent : Prop)
    (fittingPenance : Prop)
    (beforehand : warning < defect)
    (afterward : defect < response)
    (loss : ¬ repairPossible)
    (responsibility : negligent)
    (discipline : negligent → ¬ repairPossible → fittingPenance) :
    (warning < response ∧ warning ≠ response) ∧ fittingPenance := ⟨Aquinas.Tertia.prevention_and_correction_address_different_times_relative_to_a_defect warning defect response beforehand afterward,discipline responsibility loss⟩

end Aquinas.TheStageOfAnInterruptionAndTheObjectOfMemory
