import Scholasticism.Aquinas.HumanKnowledge
import Scholasticism.Aquinas.FaithAversionToFaultAndTheFourRequisitesOfJustification

namespace Aquinas.TheInstantOfJustificationAndTheOrderOfItsFourElements

/-- I-II.113.7, arg. 1. The objection appeals to choice after counsel. The inference to duration requires including the process of taking counsel within justification. -/
theorem successive_deliberation_would_make_justification_successive_if_it_were_constitutive_of_the_whole_change
    {E : Type}
    (counsel conversion : E)
    (successive : E → Prop)
    (constitutes : E → E → Prop)
    (discursive : successive counsel)
    (inclusion : constitutes counsel conversion)
    (whole : ∀ x y, constitutes x y → successive x → successive y) :
    successive conversion := whole counsel conversion inclusion discursive

/-- I-II.113.7, ad 1. Deliberation can be a path to consent, as movement toward light prepares for illumination. Aquinas locates the change itself in the consent. -/
theorem a_discursive_preparation_can_precede_an_instantaneous_consent_without_becoming_part_of_that_consent
    {E : Type}
    (counsel consent : E)
    (successive immediate : E → Prop)
    (prepares : E → E → Prop)
    (path : prepares counsel consent ∧ successive counsel)
    (decision : immediate consent)
    (boundary : ∀ e, immediate e → ¬ successive e) :
    (prepares counsel consent ∧ ¬ successive consent) ∧ counsel ≠ consent := ⟨⟨path.1,boundary consent decision⟩,fun eq => boundary consent decision (eq ▸ path.2)⟩

/-- I-II.113.7, arg. 2. The objection invokes the Prima on the impossibility of simultaneously attending to two independent intelligible forms. The reply tests its assumption of independence. -/
theorem the_two_objects_would_require_successive_attention_if_each_were_apprehended_under_its_own_distinct_form
    {E T : Type}
    (divineGood fault : E)
    (instant : T)
    (attended : E → T → Prop)
    (currentForm : T → E)
    (formOf : E → E)
    (twoActs : Prop)
    (distinct : formOf divineGood ≠ formOf fault)
    (single : ∀ x t, attended x t → formOf x = currentForm t)
    (required : twoActs → attended divineGood instant ∧ attended fault instant) :
    ¬ twoActs := by
  have restriction := Aquinas.Prima.distinct_simultaneous_intelligibles_require_a_common_form E T divineGood fault instant attended currentForm formOf distinct single
  exact fun h => restriction (required h)

/-- I-II.113.7, ad 2. Subject and predicate enter one judgment. In the same manner the opposition of sin to God explains why rejecting it and adhering to God can belong to one act. -/
theorem the_one_affirmation_of_subject_and_predicate_supplies_a_model_for_two_ordered_respects_of_one_consent
    {A O : Type}
    (consent : A)
    (divineGood fault : O)
    (embraces rejects : A → O → Prop)
    (opposedTo : O → O → Prop)
    (endChosen : embraces consent divineGood)
    (obstacle : opposedTo fault divineGood)
    (ordered : ∀ a x y, embraces a y → opposedTo x y → rejects a x) :
    ∃ a, embraces a divineGood ∧ rejects a fault := ⟨consent,endChosen,ordered consent fault divineGood endChosen obstacle⟩

/-- I-II.113.7, arg. 3. The comparison with whiteness and blackness moves from differences of intensity to a claim about the time of reception. -/
theorem grace_would_have_to_be_received_successively_if_every_gradable_form_were_received_successively
    {F : Type}
    (grace : F)
    (gradable successive : F → Prop)
    (degrees : gradable grace)
    (generalization : ∀ f, gradable f → successive f) :
    successive grace := generalization grace degrees

/-- I-II.113.7, ad 3. Aquinas appeals to the immediate reception of light by an already transparent medium. This tests a premise of the objection within his natural philosophy. -/
theorem the_variable_degree_of_light_in_air_refutes_the_general_inference_from_intensity_to_successive_reception
    {F : Type}
    (light : F)
    (gradable ready immediate successive : F → Prop)
    (air : gradable light ∧ ready light)
    (illumination : ∀ f, ready f → immediate f)
    (temporal : ∀ f, immediate f → ¬ successive f) :
    (gradable light ∧ immediate light) ∧ ¬ (∀ f, gradable f → successive f) := by
  have atOnce := illumination light air.2
  exact ⟨⟨air.1,atOnce⟩,fun all => temporal light atOnce (all light air.1)⟩

/-- I-II.113.7, arg. 4. The objection moves from the grace on which merit depends to a claimed temporal interval before voluntary action. -/
theorem requiring_a_form_as_a_principle_of_meritorious_action_gives_temporal_delay_only_under_a_temporal_priority_premise
    {E : Type}
    (gift act : E)
    (depends before : E → E → Prop)
    (merit : depends act gift)
    (temporalReading : ∀ x y, depends x y → before y x) :
    before gift act := temporalReading act gift merit

/-- I-II.113.7, ad 4. The example of fire only shows immediate beginning of operation. Aquinas requires the additional premise that an act of willing can also finish in its initial instant. -/
theorem the_instant_at_which_a_form_is_received_can_be_the_instant_of_a_completed_operation_if_the_operation_has_no_duration
    {E T : Type}
    (gift willing : E)
    (begins finishes : E → T)
    (atOnce : E → Prop)
    (simultaneousStart : begins willing = begins gift)
    (volition : atOnce willing)
    (complete : ∀ e, atOnce e → finishes e = begins e) :
    finishes willing = begins gift := (complete willing volition).trans simultaneousStart

/-- I-II.113.7, arg. 5. The objection combines two boundaries with the density of physical time. The reply disputes existence of the first boundary in that form. -/
theorem postulating_a_last_instant_of_guilt_and_a_later_first_instant_of_grace_in_dense_time_requires_an_intermediate_instant
    {T : Type}
    (lastGuilt firstGrace : T)
    (before : T → T → Prop)
    (successive : before lastGuilt firstGrace)
    (density : ∀ x y, before x y → ∃ z, before x z ∧ before z y) :
    ∃ t, before lastGuilt t ∧ before t firstGrace := density lastGuilt firstGrace successive

/-- I-II.113.7, ad 5. For any earlier instant, density provides another earlier instant nearer the boundary. The proof does not impose density on the discrete succession posited for angelic acts. -/
theorem in_dense_time_a_first_instant_of_grace_can_bound_a_prior_interval_of_guilt_that_has_no_last_instant
    {T : Type}
    (boundary : T)
    (before : T → T → Prop)
    (guilty graced : T → Prop)
    (firstGrace : graced boundary ∧ ¬ guilty boundary)
    (priorState : ∀ t, before t boundary → guilty t)
    (density : ∀ x y, before x y → ∃ z, before x z ∧ before z y) :
    (graced boundary ∧ ¬ guilty boundary) ∧ (∀ t, before t boundary → ∃ u, before t u ∧ before u boundary ∧ guilty u) := by
  refine ⟨firstGrace,?_⟩
  intro t h
  obtain ⟨u,afterT,beforeEnd⟩ := density t boundary h
  exact ⟨u,afterT,beforeEnd,priorState u beforeEnd⟩

/-- I-II.113.7, s. c.. The biblical text predicates suddenness of a sound. The gloss interprets the sign in relation to spiritual grace. -/
theorem the_sudden_sound_in_acts_and_its_gloss_supply_a_figure_for_the_spirits_prompt_coming
    {E : Type}
    (sound descent : E)
    (sudden prompt : E → Prop)
    (signifies : E → E → Prop)
    (acts : sudden sound ∧ signifies sound descent)
    (gloss : ∀ s d, sudden s → signifies s d → prompt d) :
    sudden sound ∧ prompt descent := ⟨acts.1,gloss sound descent acts.1 acts.2⟩

/-- I-II.113.7, co.. The agent can dispose the subject suddenly or through a process. The answer distinguishes the duration of preparation from the completed disposition on which the reception depends. -/
theorem a_lengthy_preparation_is_compatible_with_receiving_grace_at_the_instant_of_sufficient_disposition
    {P : Type}
    (disciple : P)
    (precededByPreparation disposedAtBoundary delayed instantReception : P → Prop)
    (history : precededByPreparation disciple)
    (ready : disposedAtBoundary disciple)
    (readiness : ∀ p, disposedAtBoundary p → ¬ delayed p)
    (arrival : ∀ p, disposedAtBoundary p → ¬ delayed p → instantReception p) :
    (precededByPreparation disciple ∧ instantReception disciple) ∧ ¬ (∀ p, precededByPreparation p → delayed p) := by
  have reception := Aquinas.MoralJustification.an_instantaneously_disposed_recipient_can_receive_the_form_at_once disposedAtBoundary delayed instantReception disciple ready readiness arrival
  exact ⟨⟨history,reception⟩,fun all => readiness disciple ready (all disciple history)⟩

/-- I-II.113.8, arg. 1. The Psalm’s order of turning from evil and doing good is read as one order under every description of the change. -/
theorem placing_every_departure_before_every_approach_would_put_remission_before_infusion
    {E : Type}
    (remission infusion : E)
    (departure approach : E → Prop)
    (prior : E → E → Prop)
    (endpoints : departure remission ∧ approach infusion)
    (orderRule : ∀ x y, departure x → approach y → prior x y) :
    prior remission infusion := orderRule remission infusion endpoints.1 endpoints.2

/-- I-II.113.8, ad 1. Aquinas changes the standpoint from the agent to the movable subject. He also offers an account in which grace is causal for both leaving guilt and attaining justice. -/
theorem the_sun_and_the_receiving_air_give_opposite_explanatory_orders_for_one_illumination
    {E : Type}
    (light removal : E)
    (agentPrior patientPrior : E → E → Prop)
    (sun : agentPrior light removal)
    (air : patientPrior removal light)
    (directional : ∀ x y, patientPrior x y → ¬ patientPrior y x) :
    (agentPrior light removal ∧ patientPrior removal light) ∧ ¬ (∀ x y, agentPrior x y → patientPrior x y) := ⟨⟨sun,air⟩,fun all => directional removal light air (all light removal sun)⟩

/-- I-II.113.8, arg. 2. The objection applies the priority of a subject’s disposition over its receiving a form to the movement of free choice and grace. -/
theorem disposition_precedes_the_reception_of_a_form_under_the_recipients_description
    {E : Type}
    (consent grace : E)
    (disposes beforeReception : E → E → Prop)
    (freeMovement : disposes consent grace)
    (principle : ∀ d f, disposes d f → beforeReception d f) :
    beforeReception consent grace := principle consent grace freeMovement

/-- I-II.113.8, ad 2. The disposition follows the action that produces it while preceding the reception for which it disposes. These are orders of nature. -/
theorem the_disposing_act_of_the_giver_the_free_disposition_and_the_reception_of_the_gift_have_three_ordered_roles
    {E : Type}
    (giving consent reception : E)
    (before : E → E → Prop)
    (source : before giving consent)
    (recipient : before consent reception)
    (transitive : ∀ x y z, before x y → before y z → before x z)
    (asymmetric : ∀ x y, before x y → ¬ before y x) :
    (before giving reception ∧ before consent reception) ∧ ¬ before consent giving := ⟨⟨transitive giving consent reception source recipient,recipient⟩,asymmetric giving consent source⟩

/-- I-II.113.8, arg. 3. The objection transfers the order of external execution to the movement of the will. -/
theorem treating_the_obstacle_as_externally_removed_before_the_motion_would_put_pardon_before_the_turn_to_god
    {E : Type}
    (removal approach : E)
    (removesObstacle reachesEnd : E → Prop)
    (before : E → E → Prop)
    (description : removesObstacle removal ∧ reachesEnd approach)
    (externalRule : ∀ x y, removesObstacle x → reachesEnd y → before x y) :
    before removal approach := externalRule removal approach description.1 description.2

/-- I-II.113.8, ad 3. The end first moves the soul. External action can remove an obstacle before anyone reaches the end. -/
theorem the_good_intended_explains_removal_of_an_obstacle_even_when_execution_requires_clearing_the_way_first
    {E : Type}
    (goal removal : E)
    (intentionPrior executionPrior : E → E → Prop)
    (purpose : intentionPrior goal removal)
    (exterior : executionPrior removal goal)
    (directional : ∀ x y, executionPrior x y → ¬ executionPrior y x) :
    (intentionPrior goal removal ∧ executionPrior removal goal) ∧ ¬ (∀ x y, intentionPrior x y → executionPrior x y) := ⟨⟨purpose,exterior⟩,fun all => directional removal goal exterior (all goal removal purpose)⟩

/-- I-II.113.8, s. c.. The counterauthority invokes a causal principle which is silent about time. -/
theorem infusion_precedes_every_other_requisite_in_nature_on_the_assumption_that_it_is_their_cause
    {E : Type}
    (infusion : E)
    (other : E → Prop)
    (causes naturallyPrior : E → E → Prop)
    (source : ∀ x, other x → causes infusion x)
    (causeOrder : ∀ x y, causes x y → naturallyPrior x y) :
    ∀ x, other x → naturallyPrior infusion x := fun x h => causeOrder infusion x (source x h)

/-- I-II.113.8, co.. The four named elements have a strict natural order. A common time for all four gives an explicit counterexample to treating a strict natural priority as universally strict in time. -/
theorem the_order_of_infusion_faith_aversion_and_pardon_is_strict_while_one_instant_can_belong_to_all_four
    (t : Nat) :
    ∃ timeOf : Aquinas.MoralJustification.Moment → Nat, (∀ m, timeOf m = t) ∧ Aquinas.MoralJustification.naturalOrder .infusion < Aquinas.MoralJustification.naturalOrder .remission ∧ ¬ (timeOf .infusion < timeOf .remission) := by
  obtain ⟨timeOf,common,i,f,r⟩ := Aquinas.MoralJustification.natural_priority_is_compatible_with_simultaneity t
  refine ⟨timeOf,common,Nat.lt_trans i (Nat.lt_trans f r),?_⟩
  rw [common,common]
  exact Nat.lt_irrefl t

end Aquinas.TheInstantOfJustificationAndTheOrderOfItsFourElements
