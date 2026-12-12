import Scholasticism.Aquinas.CharityAndFolly

namespace Aquinas.PrudenceInAction

/-- II-II.47.1, co.. A prospective judgment cannot be reduced to a sensory presentation when its object is a future contingent not yet present to sensation. -/
theorem reason_compares_present_evidence_with_what_is_not_yet_present
    {E : Type}
    (perceived futureContingent considered : E → Prop)
    (possibleEvent : E)
    (prospect : futureContingent possibleEvent)
    (anticipates : considered possibleEvent)
    (absent : ∀ e, futureContingent e → ¬ perceived e) :
    ∃ e, considered e ∧ ¬ perceived e := ⟨possibleEvent, anticipates, absent possibleEvent prospect⟩

/-- II-II.47.2, co.. The identity of the object includes its relation to an end that the agent can reach by acting. -/
theorem deliberation_about_an_action_to_be_done_is_practical
    {A E : Type}
    (feasible : A → Prop)
    (serves : A → E → Prop)
    (practicalObject : A → Prop)
    (means : A)
    (endGood : E)
    (ourPower : feasible means)
    (direction : serves means endGood)
    (practical : ∀ a e, feasible a → serves a e → practicalObject a) :
    practicalObject means := practical means endGood ourPower direction

/-- II-II.47.3, co.. The practical inference requires knowledge both of a universal principle and of the features of the singular action. -/
theorem a_universal_rule_can_be_applied_when_a_particular_case_is_recognized
    {C : Type}
    (relevant due : C → Prop)
    (circumstance : C)
    (principle : ∀ c, relevant c → due c)
    (observation : relevant circumstance) :
    due circumstance := principle circumstance observation

/-- II-II.47.4, co.. The application of a judgment to action requires the orientation of appetite that Aquinas includes in complete prudence. -/
theorem right_judgment_without_right_appetite_does_not_establish_prudence
    {A : Type}
    (judgesCorrectly wantsRightEnd prudent : A → Prop)
    (person : A)
    (judgment : judgesCorrectly person)
    (disordered : ¬ wantsRightEnd person)
    (application : ∀ p, prudent p → wantsRightEnd p) :
    judgesCorrectly person ∧ ¬ prudent person := ⟨judgment, fun h => disordered (application person h)⟩

/-- II-II.47.5, co.. A common material object can be considered under a practical or a speculative aspect, so the material object alone does not specify the habit. -/
theorem different_formal_objects_distinguish_prudence_from_another_intellectual_habit
    {H M F : Type}
    (matter : H → M)
    (aspect : H → F)
    (prudence contemplation : H)
    (shared : matter prudence = matter contemplation)
    (formalObjects : aspect prudence ≠ aspect contemplation) :
    matter prudence = matter contemplation ∧ prudence ≠ contemplation := ⟨shared, fun h => formalObjects (congrArg aspect h)⟩

/-- II-II.47.6, co.. Two different means ordered to the same end distinguish practical selection from the original specification of that end. -/
theorem application_of_a_fixed_end_leaves_open_different_possible_means
    {A E : Type}
    (endOf : A → E)
    (first second : A)
    (options : first ≠ second)
    (endFixed : endOf first = endOf second) :
    ¬ (∀ a b, endOf a = endOf b → a = b) := fun h => options (h first second endFixed)

/-- II-II.47.7, co.. The end of acting in accordance with reason is specified in advance, while circumstances determine which available response conforms to it. -/
theorem the_mean_in_a_particular_action_can_be_found_by_reasoning_about_means
    {A C : Type}
    (fits reachesMean : A → C → Prop)
    (first second : A)
    (circumstances : C)
    (fitness : fits first circumstances)
    (defect : ¬ fits second circumstances)
    (criterion : ∀ a c, reachesMean a c ↔ fits a c) :
    reachesMean first circumstances ∧ ¬ reachesMean second circumstances := ⟨(criterion first circumstances).mpr fitness, fun h => defect ((criterion second circumstances).mp h)⟩


/-- The three acts Aquinas distinguishes in bringing a practical judgment
to bear on action. -/
structure PracticalProcess where
  counselled : Prop
  judged : Prop
  commanded : Prop

def Applied (p : PracticalProcess) : Prop :=
  p.counselled ∧ p.judged ∧ p.commanded

/-- II-II.47.8, co. Command distinguishes the actual application of practical reason from a process stopping with a correct judgment. -/
theorem sound_deliberation_and_judgment_can_stop_before_command :
    ∃ p : PracticalProcess, p.counselled ∧ p.judged ∧ ¬ Applied p := by
  refine ⟨⟨True, True, False⟩, trivial, trivial, ?_⟩
  exact fun application => application.2.2

/-- II-II.47.9, co.. Aquinas assigns solicitude to the prompt carrying out of what reason has considered, allowing deliberation and execution to differ in pace. -/
theorem careful_deliberation_is_compatible_with_prompt_execution
    {A : Type}
    (deliberateInquiry promptExecution : A → Prop)
    (action : A)
    (counsel : deliberateInquiry action)
    (diligence : promptExecution action) :
    ¬ (∀ a, deliberateInquiry a → ¬ promptExecution a) := fun h => h action counsel diligence

/-- II-II.47.10, co.. When a good is genuinely common and agents can work toward it, considering suitable means is an exercise of practical reasoning. -/
theorem practical_reason_can_choose_means_for_a_common_good
    {A E : Type}
    (commonGood : E → Prop)
    (consideredMeans : A → E → Prop)
    (policy : A)
    (peace : E)
    (endOfCommunity : commonGood peace)
    (deliberation : consideredMeans policy peace) :
    ∃ e, commonGood e ∧ (∃ a, consideredMeans a e) := ⟨peace, endOfCommunity, policy, deliberation⟩

/-- II-II.47.11, co.. The household’s common good and the city’s common good distinguish the work of household and political prudence. -/
theorem different_communities_can_specify_different_kinds_of_prudence
    {H E : Type}
    (endOf : H → E)
    (household civic : H)
    (householdGood cityGood : E)
    (home : endOf household = householdGood)
    (city : endOf civic = cityGood)
    (ends : householdGood ≠ cityGood) :
    household ≠ civic := fun h => ends (home.symm.trans ((congrArg endOf h).trans city))

/-- II-II.47.12, co.. A citizen receiving direction may still exercise reason in what that citizen does, making room for prudence on the side of the governed. -/
theorem being_governed_does_not_remove_an_agents_own_practical_judgment
    {P : Type}
    (governed exercisesJudgment : P → Prop)
    (citizen : P)
    (direction : governed citizen)
    (rationalAgency : exercisesJudgment citizen) :
    ¬ (∀ p, governed p → ¬ exercisesJudgment p) := fun h => h citizen direction rationalAgency

/-- II-II.47.13, co.. The effectiveness of means in achieving an object does not secure the goodness of that object required by genuine prudence. -/
theorem skill_in_choosing_means_to_a_bad_end_is_not_complete_prudence
    {A G : Type}
    (suitedTo : A → G → Prop)
    (goodEnd : G → Prop)
    (trulyPrudentAt : A → G → Prop)
    (means : A)
    (endInView : G)
    (effectiveness : suitedTo means endInView)
    (corruptEnd : ¬ goodEnd endInView)
    (rightAim : ∀ a g, trulyPrudentAt a g → goodEnd g) :
    suitedTo means endInView ∧ ¬ trulyPrudentAt means endInView := ⟨effectiveness, fun h => corruptEnd (rightAim means endInView h)⟩

/-- II-II.47.14, co.. Aquinas applies his earlier account of the connection of virtues through charity to prudence as one of those virtues. -/
theorem grace_and_the_connection_of_virtues_yield_prudence
    {P V : Type}
    (inGrace inCharity : P → Prop)
    (infusedVirtue : V → Prop)
    (possesses : P → V → Prop)
    (person : P)
    (prudence : V)
    (grace : inGrace person)
    (charity : ∀ p, inGrace p → inCharity p)
    (connection : ∀ p v, inCharity p → infusedVirtue v → possesses p v)
    (virtue : infusedVirtue prudence) :
    possesses person prudence := connection person prudence (charity person grace) virtue

/-- II-II.47.15, co.. A learner may possess first practical principles while lacking the experience needed for judgment about contingent means. -/
theorem natural_knowledge_of_an_end_leaves_particular_means_to_be_learned
    {P : Type}
    (knowsPrinciples experienced maturePrudence : P → Prop)
    (learner : P)
    (nature : knowsPrinciples learner)
    (newSituation : ¬ experienced learner)
    (practice : ∀ p, maturePrudence p → experienced p) :
    knowsPrinciples learner ∧ ¬ maturePrudence learner := ⟨nature, fun h => newSituation (practice learner h)⟩

/-- II-II.47.16, co.. Although prudence includes more than stored knowledge, failure to recall a needed fact can obstruct the practical use of knowledge. -/
theorem forgetting_a_necessary_fact_can_impede_a_particular_command
    {P F : Type}
    (recalls : P → F → Prop)
    (effectivelyCommands : P → Prop)
    (agent : P)
    (fact : F)
    (lost : ¬ recalls agent fact)
    (dependence : ∀ p, effectivelyCommands p → recalls p fact) :
    ¬ effectivelyCommands agent := fun h => lost (dependence agent h)

end Aquinas.PrudenceInAction
