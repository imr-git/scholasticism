import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Aquinas.SensoryMovementsDeliberationAndTheLastEnd

namespace Aquinas.CulpableIgnoranceAndTheGovernanceOfDelight

/-- I-II.74.5, arg. 1. The objection moves from an ignorance that excuses to a general exclusion of culpability in reason. -/
theorem excusing_some_ignorance_would_exclude_fault_from_reason_only_if_every_rational_defect_were_equally_excusing
    {A : Type}
    (caseOfError : A)
    (defect excuses culpable : A → Prop)
    (error : defect caseOfError)
    (generalization : ∀ a, defect a → excuses a)
    (totalExcuse : ∀ a, excuses a → ¬ culpable a) :
    ¬ culpable caseOfError := totalExcuse _ (generalization _ error)

/-- I-II.74.5, ad 1. Aquinas compares a defect in knowing what cannot be known with a failure concerning what the agent can and ought to know. It is the second that can be imputed. -/
theorem ignorance_of_something_beyond_ones_capacity_and_neglect_of_an_accessible_duty_of_knowledge_need_different_assessments
    {A : Type}
    (inaccessible neglected : A)
    (misses canKnow oughtKnow imputable : A → Prop)
    (unreachable : misses inaccessible ∧ ¬ canKnow inaccessible)
    (culpabilityRequiresCapacity : ∀ a, imputable a → canKnow a)
    (neglect : misses neglected ∧ canKnow neglected ∧ oughtKnow neglected)
    (blame : ∀ a, misses a → canKnow a → oughtKnow a → imputable a) :
    (¬ imputable inaccessible ∧ imputable neglected) ∧ ¬ (∀ a, misses a → ¬ imputable a) := by
  have n : ¬ imputable inaccessible := fun h => unreachable.2 (culpabilityRequiresCapacity _ h)
  have c := blame _ neglect.1 neglect.2.1 neglect.2.2
  exact ⟨⟨n,c⟩,fun all => all _ neglect.1 c⟩

/-- I-II.74.5, arg. 2. The objection takes the will as first subject but reason as its prior director, reading both priorities in one asymmetric order. -/
theorem reason_would_be_excluded_if_the_first_subject_were_prior_to_every_other_subject_in_the_very_order_in_which_reason_precedes_will
    {P : Type}
    (reason will : P)
    (before : P → P → Prop)
    (eligible : P → Prop)
    (direction : before reason will)
    (primacy : ∀ p, eligible p → before will p)
    (asymmetric : ∀ x y, before x y → ¬ before y x) :
    ¬ eligible reason := fun h => asymmetric _ _ direction (primacy _ h)

/-- I-II.74.5, ad 2. The reply differentiates reciprocal movement. Priority of reason under one respect does not exclude voluntary exercise of a rational act under another. -/
theorem reason_can_direct_the_object_of_willing_and_will_can_move_the_exercise_of_reason_in_distinct_respects
    {P R : Type}
    (reason will : P)
    (object exercise : R)
    (moves : P → P → R → Prop)
    (direction : moves reason will object)
    (willing : moves will reason exercise)
    (distinct : object ≠ exercise) :
    (moves reason will object ∧ moves will reason exercise) ∧ ¬ (∀ r s, moves reason will r → moves will reason s → r = s) := ⟨⟨direction,willing⟩,fun all => distinct (all _ _ direction willing)⟩

/-- I-II.74.5, arg. 3. Natural quickness and slowness exemplify differences of ability. To extend the conclusion to every rational error would require every such error to have that same involuntariness. -/
theorem the_objection_about_natural_differences_in_intelligence_excludes_blame_for_a_defect_that_is_in_fact_beyond_control
    {A : Type}
    (naturalDefect : A)
    (underControl personallyCulpable : A → Prop)
    (nature : ¬ underControl naturalDefect)
    (necessary : ∀ a, personallyCulpable a → underControl a) :
    ¬ personallyCulpable naturalDefect := fun h => nature (necessary _ h)

/-- I-II.74.5, s. c.. Augustine Trinity XII and Lombard II.24 distinguish the higher and lower offices. Distinguishing sites of fault by office does not require two minds. -/
theorem two_offices_in_which_fault_can_be_found_can_belong_to_one_rational_mind
    {P M : Type}
    (higher lower : P)
    (bearer : P → M)
    (attendsEternal admitsFault : P → Prop)
    (oneMind : bearer higher = bearer lower)
    (high : attendsEternal higher)
    (low : ¬ attendsEternal lower)
    (testimony : admitsFault higher ∧ admitsFault lower) :
    (higher ≠ lower ∧ bearer higher = bearer lower) ∧ admitsFault higher ∧ admitsFault lower := ⟨Lombard.distinct_offices_of_one_reason_do_not_require_two_rational_souls higher lower bearer attendsEternal oneMind high low,testimony⟩

/-- I-II.74.5, co.. Reason can fail in its own act of knowing and in its governance of other powers. A culpable omission of knowledge presupposes both accessibility and duty. -/
theorem neglecting_accessible_truth_and_failing_after_deliberation_to_direct_an_appetite_are_two_possible_rational_faults
    {A : Type}
    (ignorance permission : A)
    (misses canKnow oughtKnow negligent judged allows misdirects : A → Prop)
    (neglect : misses ignorance ∧ canKnow ignorance ∧ oughtKnow ignorance)
    (knowledgeRule : ∀ a, misses a → canKnow a → oughtKnow a → negligent a)
    (deliberation : judged permission ∧ allows permission)
    (directionRule : ∀ a, judged a → allows a → misdirects a) :
    negligent ignorance ∧ misdirects permission := ⟨Aquinas.MoralSinSubject.culpable_error_requires_the_possibility_and_duty_of_knowing misses canKnow oughtKnow negligent ignorance neglect.1 neglect.2.1 neglect.2.2 knowledgeRule,directionRule _ deliberation.1 deliberation.2⟩

/-- I-II.74.6, arg. 1. The objection moves from the proximate appetitive power to an exclusive assignment of the fault. That exclusivity is an additional premise. -/
theorem distinguishing_the_appetitive_and_apprehensive_faculties_does_not_settle_whether_delight_can_also_involve_fault_of_direction
    {A P : Type}
    (delight : A)
    (appetite reason : P)
    (proximate : A → P)
    (faultIn : A → P → Prop)
    (origin : proximate delight = appetite)
    (powers : reason ≠ appetite)
    (exclusivity : ∀ a p, faultIn a p → p = proximate a) :
    ¬ faultIn delight reason := fun h => powers ((exclusivity _ _ h).trans origin)

/-- I-II.74.6, ad 1. Acts remaining in their principles permit different relations to first mover and proximate source. There is no inference to an identity of the two faculties. -/
theorem one_delight_can_have_appetite_as_its_proximate_source_and_reason_as_its_first_moving_principle
    {A P : Type}
    (delight : A)
    (appetite reason : P)
    (proximate firstMover : A → P)
    (near : proximate delight = appetite)
    (first : firstMover delight = reason)
    (distinction : appetite ≠ reason) :
    (proximate delight = appetite ∧ firstMover delight = reason) ∧ proximate delight ≠ firstMover delight := ⟨⟨near,first⟩,fun eq => distinction (near.symm.trans (eq.trans first))⟩

/-- I-II.74.6, arg. 2. The objector takes the proper object of appetite as outside reason’s own cognitive object. The reply distinguishes direction of another power. -/
theorem an_argument_from_a_sensory_object_excludes_rational_responsibility_only_if_responsibility_is_confined_to_the_immediate_object_of_the_facultys_own_act
    {O : Type}
    (pleasure : O)
    (sensible properCognitive rationalResponsibility : O → Prop)
    (caseOfPleasure : sensible pleasure ∧ ¬ properCognitive pleasure)
    (proposed : ∀ x, rationalResponsibility x → properCognitive x) :
    ¬ rationalResponsibility pleasure := fun h => caseOfPleasure.2 (proposed _ h)

/-- I-II.74.6, ad 2. The scope of government of lower powers exceeds the objects of reason considered only as a knowing faculty. -/
theorem reasons_directive_office_can_extend_to_a_sensory_pleasure_that_is_not_the_proper_object_of_its_act_of_knowing
    {O : Type}
    (object : O)
    (sensible governable properCognitive underDirection : O → Prop)
    (caseOfPleasure : sensible object ∧ governable object ∧ ¬ properCognitive object)
    (governance : ∀ x, governable x → underDirection x) :
    (sensible object ∧ underDirection object) ∧ ¬ (∀ x, underDirection x → properCognitive x) := by
  have d := governance _ caseOfPleasure.2.1
  exact ⟨⟨caseOfPleasure.1,d⟩,fun all => caseOfPleasure.2.2 (all _ d)⟩

/-- I-II.74.6, arg. 3. The objector construes morosa as simply lengthy. A shared faculty can support pleasures of different durations. -/
theorem a_difference_in_duration_cannot_assign_a_delight_to_a_new_power_if_duration_is_the_only_difference_between_the_cases
    {A P : Type}
    (long short : A)
    (duration : A → Nat)
    (faculty : A → P)
    (lasting : duration short < duration long)
    (same : faculty short = faculty long) :
    ¬ (∀ x y, faculty x = faculty y → duration x = duration y) := fun all => Nat.ne_of_lt lasting (all _ _ same)

/-- I-II.74.6, ad 3. Augustine gives willing retention and turning the object over in thought as the operative distinction. It is the deliberative relation, not elapsed time considered on its own, that is measured. -/
theorem equal_clock_time_can_accompany_deliberate_indulgence_in_one_case_and_prompt_rejection_in_another
    {A : Type}
    (indulged rejected : A)
    (duration : A → Nat)
    (willinglyRetains morose : A → Prop)
    (clock : duration indulged = duration rejected)
    (contrast : willinglyRetains indulged ∧ ¬ willinglyRetains rejected)
    (criterion : ∀ a, morose a ↔ willinglyRetains a) :
    (morose indulged ∧ ¬ morose rejected) ∧ ¬ (∀ x y, duration x = duration y → morose x → morose y) := by
  have yes := (criterion _).2 contrast.1
  have no : ¬ morose rejected := fun h => contrast.2 ((criterion _).1 h)
  exact ⟨⟨yes,no⟩,fun all => no (all _ _ clock yes)⟩

/-- I-II.74.6, s. c.. Trinity XII and Lombard II.24.10 apply the image to the office of lower reason. The psychological claim concerns an inner consent already given with no command to put it into effect. -/
theorem the_woman_eating_alone_figures_consent_to_the_delight_of_thought_without_a_decision_to_execute_the_action
    {A : Type}
    (episode : A)
    (lowerAssent enjoysThought commandsDeed : A → Prop)
    (delight : lowerAssent episode ∧ enjoysThought episode)
    (limited : ¬ commandsDeed episode) :
    (lowerAssent episode ∧ ¬ commandsDeed episode) ∧ ¬ (∀ a, lowerAssent a → commandsDeed a) := ⟨⟨delight.1,limited⟩,fun all => limited (all _ delight.1)⟩

/-- I-II.74.6, co.. Aquinas distinguishes reason commanding the passion from reason failing to restrain its indulgence after judgment. The second grounds the attribution of lingering delight. -/
theorem the_deliberate_permission_of_a_recognized_disordered_movement_can_be_a_fault_of_reason_without_a_positive_command_to_provoke_it
    {A : Type}
    (movement : A)
    (judged canRestrain permits directsBadly commands : A → Prop)
    (recognition : judged movement)
    (power : canRestrain movement)
    (permission : permits movement)
    (failure : ∀ a, judged a → canRestrain a → permits a → directsBadly a)
    (uncommanded : ¬ commands movement) :
    (directsBadly movement ∧ ¬ commands movement) ∧ ¬ (∀ a, directsBadly a → commands a) := by
  have r := Aquinas.MoralSinSubject.deliberately_allowing_disorder_implicates_reason judged canRestrain permits directsBadly movement recognition power permission failure
  exact ⟨⟨r,uncommanded⟩,fun all => uncommanded (all _ r)⟩

end Aquinas.CulpableIgnoranceAndTheGovernanceOfDelight
