import Scholasticism.Aquinas.AcquisitionLossAndSensesOfPrudenceDisputed
import Scholasticism.Aquinas.PrudenceIntegralParts

namespace Aquinas.MemoryUnderstandingAndLearningDisputed

/-- II-II.49.1, arg. 1. The objector assigns memory to sensation and prudence to reason and rules out cooperation across these seats. -/
theorem the_argument_from_different_faculties_requires_each_integral_condition_to_inhere_in_the_same_faculty_as_the_whole
    {H F : Type}
    (seat : H → F)
    (integralTo : H → H → Prop)
    (memory prudence : H)
    (differentSeats : seat memory ≠ seat prudence)
    (partRule : ∀ x y, integralTo x y → seat x = seat y) :
    ¬ integralTo memory prudence := fun h => differentSeats (partRule memory prudence h)

/-- II-II.49.1, arg. 2. The objector takes memory’s natural origin and prudence’s increase through exercise to be incompatible between a whole and its parts. -/
theorem the_objection_from_natural_memory_treats_natural_origin_as_excluding_cooperation_in_an_acquired_habit
    {H : Type}
    (natural acquired : H → Prop)
    (integralTo : H → H → Prop)
    (memory prudence : H)
    (nature : natural memory)
    (practice : acquired prudence)
    (exclusion : ∀ x y, natural x → acquired y → ¬ integralTo x y) :
    ¬ integralTo memory prudence := exclusion memory prudence nature practice

/-- II-II.49.1, arg. 3. The objector treats different temporal directions as excluding the service of memory to prudent anticipation. -/
theorem the_objection_from_past_and_future_requires_identity_of_the_times_represented_by_memory_and_by_counsel
    {H T : Type}
    (temporalObject : H → T)
    (requiredBy : H → H → Prop)
    (memory prudence : H)
    (past future : T)
    (subjects : temporalObject memory = past ∧ temporalObject prudence = future)
    (difference : past ≠ future)
    (requirement : ∀ x y, requiredBy x y → temporalObject x = temporalObject y) :
    ¬ requiredBy memory prudence := fun h => difference (subjects.1.symm.trans ((requirement memory prudence h).trans subjects.2))

/-- II-II.49.1, s. c.. Cicero supplies the classification reported in the contrary. Reading its members as integral requirements yields the instance for memory. -/
theorem ciceros_rhetorical_division_counts_memory_among_the_conditions_belonging_to_prudence
    {H : Type}
    (namedByCicero integralRequirement : H → Prop)
    (memory : H)
    (list : namedByCicero memory)
    (interpretation : ∀ h, namedByCicero h → integralRequirement h) :
    integralRequirement memory := interpretation memory list

/-- II-II.49.1, ad 1. Aquinas points back to the application of universal knowledge to sensory particulars. With remembered identification as the minor premise, the earlier practical syllogism yields the singular judgment. -/
theorem an_earlier_remembered_particular_can_supply_a_case_needed_for_a_rational_application
    {C : Type}
    (recognized due : C → Prop)
    (rememberedCase : C)
    (ruleGiven : ∀ c, recognized c → due c)
    (evidence : recognized rememberedCase) :
    due rememberedCase := Aquinas.PrudenceInAction.a_universal_rule_can_be_applied_when_a_particular_case_is_recognized recognized due rememberedCase ruleGiven evidence

/-- An ordered cue models the second of Aquinas’s four aids to memory. -/
def followCue {A : Type} (nextCue : A → A) : Nat → A → A
  | 0, a => a
  | n + 1, a => nextCue (followCue nextCue n a)

/-- II-II.49.1, ad 2. Recollection may proceed from an intermediate item in the same ordering. -/
theorem a_memorial_sequence_can_recover_a_later_item_by_ordered_recollection
    {A : Type} (nextCue : A → A) (m n : Nat) (first : A) :
    followCue nextCue (m + n) first = followCue nextCue n (followCue nextCue m first) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg nextCue ih

/-- II-II.49.1, ad 3. Remembering a past event can supply evidence for present counsel about a future event even though the events themselves differ. -/
theorem past_evidence_and_a_future_decision_can_have_distinct_objects_while_the_former_supports_the_latter
    {E : Type}
    (past future : E → Prop)
    (evidenceFor : E → E → Prop)
    (earlier later : E)
    (times : past earlier ∧ future later)
    (separation : ∀ e, past e → ¬ future e)
    (relevance : evidenceFor earlier later) :
    ∃ x y, x ≠ y ∧ past x ∧ future y ∧ evidenceFor x y := ⟨earlier, later, fun h => separation earlier times.1 (h ▸ times.2), times.1, times.2, relevance⟩

/-- II-II.49.2, arg. 1. The objection applies exclusion between coordinate intellectual virtues to understanding as a supposed constituent of prudence. -/
theorem the_argument_from_the_division_of_intellectual_virtues_treats_every_use_of_understanding_as_the_same_habit
    {H : Type}
    (coordinate integralTo : H → H → Prop)
    (understanding prudence : H)
    (division : coordinate understanding prudence)
    (exclusion : ∀ x y, coordinate x y → ¬ integralTo x y) :
    ¬ integralTo understanding prudence := exclusion understanding prudence division

/-- II-II.49.2, arg. 2. The objector moves from correspondence of the gift to faith to its exclusion from prudence under the same designation. -/
theorem the_objection_from_the_gift_of_understanding_requires_its_correlation_with_faith_to_be_exclusive
    {H V : Type}
    (corresponds : H → V → Prop)
    (understanding : H)
    (faith prudence : V)
    (gift : corresponds understanding faith)
    (uniqueness : ∀ x v w, corresponds x v → corresponds x w → v = w)
    (differentVirtues : faith ≠ prudence) :
    ¬ corresponds understanding prudence := fun h => differentVirtues (uniqueness understanding faith prudence gift h)

/-- II-II.49.2, arg. 3. The objection restricts understanding to universals while prudence needs a singular operable object. -/
theorem limiting_understanding_to_universals_would_exclude_the_particular_minor_premise
    {O : Type}
    (singular graspedByUnderstanding : O → Prop)
    (minor : O)
    (caseGiven : singular minor)
    (restriction : ∀ x, graspedByUnderstanding x → ¬ singular x) :
    ¬ graspedByUnderstanding minor := fun h => restriction minor h caseGiven

/-- II-II.49.2, s. c.. The opposing authorities use differing terms. Identifying their referents transfers inclusion of the same item across the two terminologies. -/
theorem ciceros_intelligentia_and_macrobiuss_intellectus_can_designate_one_item_in_the_two_lists
    {T H : Type}
    (referent : T → H)
    (listedByCicero listedByMacrobius : H → Prop)
    (intelligentia intellectus : T)
    (cicero : listedByCicero (referent intelligentia))
    (macrobius : listedByMacrobius (referent intellectus))
    (gloss : referent intelligentia = referent intellectus) :
    ∃ h, listedByCicero h ∧ listedByMacrobius h := ⟨referent intellectus, gloss ▸ cicero, macrobius⟩

/-- II-II.49.2, ad 1. Aquinas’s example of the universal practical principle is that wrong is to be done to no one. Identifying this action as wrong supplies the minor needed to exclude its performance. -/
theorem the_rule_against_doing_wrong_can_reach_the_singular_action_only_with_a_singular_minor
    {A : Type}
    (wrongful permissible : A → Prop)
    (act : A)
    (principle : ∀ a, wrongful a → ¬ permissible a)
    (singularEstimate : wrongful act) :
    ¬ permissible act := Aquinas.PrudenceInAction.a_universal_rule_can_be_applied_when_a_particular_case_is_recognized wrongful (fun a => ¬ permissible a) act principle singularEstimate

/-- II-II.49.2, ad 2. The reply distinguishes the objects designated by the names of the gift and the integral part of prudence. -/
theorem a_grasp_of_a_singular_practical_principle_can_differ_in_object_from_the_gifts_penetration_of_divine_things
    {H O : Type}
    (objectOf : H → O)
    (gift practicalInsight : H)
    (divineThing singularPractical : O)
    (giftObject : objectOf gift = divineThing)
    (practicalObject : objectOf practicalInsight = singularPractical)
    (distinction : divineThing ≠ singularPractical) :
    gift ≠ practicalInsight := fun h => distinction (giftObject.symm.trans ((congrArg objectOf h).trans practicalObject))

/-- II-II.49.2, ad 3. The reply gives two grounds for naming one apprehension. Its standing as a starting point and its singular object are compatible. -/
theorem one_singular_practical_premise_can_be_called_understood_as_a_principle_and_sensed_as_particular
    {O : Type}
    (principle singular calledUnderstanding calledInteriorSense : O → Prop)
    (premise : O)
    (minor : principle premise ∧ singular premise)
    (intellectualName : ∀ x, principle x → calledUnderstanding x)
    (sensoryName : ∀ x, singular x → calledInteriorSense x) :
    calledUnderstanding premise ∧ calledInteriorSense premise := ⟨intellectualName premise minor.1, sensoryName premise minor.2⟩

/-- II-II.49.3, arg. 1. The objection claims that every intellectual virtue needs teachability and then excludes special appropriation to prudence. -/
theorem the_argument_against_docility_treats_a_condition_shared_by_intellectual_virtues_as_improper_to_any_one
    {H : Type}
    (intellectual needsTeaching : H → Prop)
    (peculiar : H → Prop)
    (prudence : H)
    (common : ∀ h, intellectual h → needsTeaching h)
    (ruleGiven : (∀ h, intellectual h → needsTeaching h) → ¬ peculiar prudence) :
    ¬ peculiar prudence := ruleGiven common

/-- II-II.49.3, arg. 2. The objector treats aptitude for instruction as wholly natural and excludes what is entirely beyond agency from virtue. -/
theorem the_objection_from_natural_disposition_excludes_docility_only_if_it_is_entirely_outside_voluntary_cultivation
    {H : Type}
    (cultivable integralToVirtue : H → Prop)
    (docility : H)
    (naturalOnly : ¬ cultivable docility)
    (agency : ∀ h, integralToVirtue h → cultivable h) :
    ¬ integralToVirtue docility := fun h => naturalOnly (agency docility h)

/-- II-II.49.3, arg. 3. The objection separates the offices of teacher and pupil as if one person could exercise only one of them. -/
theorem the_teacher_pupil_objection_assumes_the_person_giving_a_command_cannot_also_be_learning
    {P : Type}
    (teacher learner prudent docile : P → Prop)
    (agent : P)
    (teaching : prudent agent → teacher agent)
    (learning : docile agent → learner agent)
    (disjoint : ∀ p, teacher p → ¬ learner p) :
    ¬ (prudent agent ∧ docile agent) := fun h => disjoint agent (teaching h.1) (learning h.2)

/-- II-II.49.3, s. c.. Macrobius’s account of Plotinus’s division supplies the historical attribution for the inclusion of docility. -/
theorem the_macrobian_report_of_plotinus_enrolls_docility_among_the_required_parts
    {H : Type}
    (includedByPlotinus reportedByMacrobius : H → Prop)
    (docility : H)
    (division : includedByPlotinus docility)
    (report : ∀ h, includedByPlotinus h → reportedByMacrobius h) :
    includedByPlotinus docility ∧ reportedByMacrobius docility := ⟨division, report docility division⟩

/-- II-II.49.3, ad 1. Aquinas points back to the variety of particulars. Applying the article’s proof to such a case shows the particular epistemic gain from docility. -/
theorem the_shared_value_of_teaching_is_compatible_with_a_specific_need_created_by_cases_outside_ones_experience
    {P C : Type}
    (encountered teaches learned : P → C → Prop)
    (elder pupil : P)
    (caseInPoint : C)
    (oneLife : ¬ encountered pupil caseInPoint)
    (eldersCase : encountered elder caseInPoint)
    (instruction : teaches elder caseInPoint)
    (receptive : ∀ c, encountered elder c → teaches elder c → learned pupil c) :
    learned pupil caseInPoint ∧ ¬ encountered pupil caseInPoint := Aquinas.PrudenceIntegralParts.learning_from_an_experienced_person_extends_ones_access_to_cases encountered teaches learned elder pupil caseInPoint oneLife eldersCase instruction receptive

/-- II-II.49.3, ad 2. Aquinas places aptitude in nature and its cultivation in attention to an experienced teacher. Comparing two learners with the same aptitude exhibits the possible effect of differing attention. -/
theorem a_natural_capacity_to_learn_and_repeated_voluntary_attention_have_different_roles_in_achieved_docility
    {P : Type}
    (apt attends trained : P → Prop)
    (first second : P)
    (aptitudes : apt first ∧ apt second)
    (contrastInStudy : attends first ∧ ¬ attends second)
    (practice : ∀ p, apt p → (trained p ↔ attends p)) :
    trained first ∧ ¬ trained second := ⟨(practice first aptitudes.1).2 contrastInStudy.1, fun h => contrastInStudy.2 ((practice second aptitudes.2).1 h)⟩

/-- II-II.49.3, ad 3. The reply says even those in authority lack complete command of particulars. Another deliberator’s perception of what they missed directly instantiates the earlier theorem on shared counsel. -/
theorem even_a_person_entrusted_with_decisions_can_need_someone_elses_knowledge_of_a_case
    {P C : Type}
    (notices : P → C → Prop)
    (inCouncil : P → Prop)
    (leader adviser : P)
    (circumstance : C)
    (otherMember : inCouncil adviser)
    (observed : notices adviser circumstance)
    (missed : ¬ notices leader circumstance) :
    (∃ p, inCouncil p ∧ notices p circumstance) ∧ leader ≠ adviser := Aquinas.MoralCounsel.counsel_collects_overlooked_circumstances notices inCouncil leader adviser circumstance otherMember observed missed

/-- II-II.49.4, arg. 1. The objection reads the Posterior Analytics as limiting sagacity to demonstrative middle terms. -/
theorem a_restriction_of_ready_discernment_to_demonstrative_middle_terms_would_exclude_it_from_contingent_practical_inquiry
    {C : Type}
    (demonstrative prudential admitsSagacity : C → Prop)
    (practicalCase : C)
    (inquiry : prudential practicalCase)
    (contingent : ∀ c, prudential c → ¬ demonstrative c)
    (restriction : ∀ c, admitsSagacity c → demonstrative c) :
    ¬ admitsSagacity practicalCase := fun h => contingent practicalCase inquiry (restriction practicalCase h)

/-- II-II.49.4, arg. 2. Aquinas reports the objection that quick conjecture cannot belong to counsel because counsel can require sustained attention. -/
theorem the_objection_about_speed_assumes_every_part_of_good_counsel_must_itself_be_slow
    {A : Type}
    (quick slow partOfCounsel : A → Prop)
    (conjecture : A)
    (readiness : quick conjecture)
    (contrast : ∀ a, slow a → ¬ quick a)
    (restriction : ∀ a, partOfCounsel a → slow a) :
    ¬ partOfCounsel conjecture := fun h => contrast conjecture (restriction conjecture h) readiness

/-- II-II.49.4, arg. 3. The objection assumes that every use of conjecture which belongs to rhetoric thereby lies outside prudence. -/
theorem assigning_conjecture_to_rhetoric_excludes_its_prudential_use_only_with_exclusive_jurisdiction
    {A : Type}
    (rhetorical prudential conjectural : A → Prop)
    (inference : A)
    (conjecture : conjectural inference)
    (assignment : ∀ a, conjectural a → rhetorical a)
    (exclusion : ∀ a, rhetorical a → ¬ prudential a) :
    ¬ prudential inference := exclusion inference (assignment inference conjecture)

/-- II-II.49.4, s. c.. The contrary connects Isidore’s account of alert promptness with solicitude previously ascribed to prudent action. -/
theorem isidores_account_of_solicitude_connects_readiness_with_an_already_ascribed_prudential_act
    {A : Type}
    (solicitous prudential ready : A → Prop)
    (act : A)
    (exampleGiven : solicitous act)
    (previous : ∀ a, solicitous a → prudential a)
    (isidore : ∀ a, solicitous a → ready a) :
    ∃ a, prudential a ∧ ready a := ⟨act, previous act exampleGiven, isidore act exampleGiven⟩

/-- II-II.49.4, ad 1. Aquinas’s Aristotelian example concerns new friends and a conjectured common adversary. The model distinguishes a proposed explanation from a demonstrative entailment. -/
theorem a_hypothesis_about_a_practical_relation_can_explain_an_observation_without_becoming_its_unique_explanation
    {C : Type}
    (friends commonAdversary : C → Prop)
    (first second : C)
    (proposedCase : friends first ∧ commonAdversary first)
    (otherPossibleCase : friends second ∧ ¬ commonAdversary second) :
    (∃ c, friends c ∧ commonAdversary c) ∧ ¬ (∀ c, friends c → commonAdversary c) := ⟨⟨first, proposedCase⟩, fun h => otherPossibleCase.2 (h second otherPossibleCase.1)⟩

/-- II-II.49.4, ad 2. The reply distinguishes skill at conjecture from good counsel and notes the unexpected case. The article’s main proof isolates the available immediate discernment. -/
theorem an_unexpected_case_can_call_for_prompt_judgment_even_if_the_general_virtue_of_counsel_allows_slow_inquiry
    {C : Type}
    (canConsult discoversFitting : C → Prop)
    (suddenCase : C)
    (urgency : ¬ canConsult suddenCase)
    (readiness : discoversFitting suddenCase) :
    ¬ (∀ c, discoversFitting c → canConsult c) := Aquinas.PrudenceIntegralParts.a_sudden_case_can_admit_discovery_without_time_to_consult canConsult discoversFitting suddenCase urgency readiness

/-- II-II.49.4, ad 3. The two disciplines can share an object and a conjecture, which refutes an exclusive assignment of that kind of inference to rhetoric. -/
theorem a_conjecture_about_a_practical_matter_can_contribute_both_to_rhetoric_and_to_prudence
    {A : Type}
    (rhetorical prudential conjectural : A → Prop)
    (inference : A)
    (shared : rhetorical inference ∧ prudential inference)
    (uncertainInference : conjectural inference) :
    ∃ a, conjectural a ∧ rhetorical a ∧ prudential a := ⟨inference, uncertainInference, shared⟩

end Aquinas.MemoryUnderstandingAndLearningDisputed
