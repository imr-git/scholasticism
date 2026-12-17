import Scholasticism.Aquinas.MoralVirtueConnection
import Scholasticism.Aquinas.TheOppositesOfVirtueAndTheSensesOfNature

namespace Aquinas.HabitActAndTheLossOfAnInfusedVirtue

/-- I-II.71.3, arg. 1. The objection transfers the preference for an enduring good into a scale of badness defined by duration. -/
theorem a_duration_measure_ranks_the_enduring_vice_above_a_passing_bad_act
    {D : Type}
    (habit act : D)
    (outlasts worse : D → D → Prop)
    (duration : outlasts habit act)
    (measure : ∀ x y, outlasts x y → worse x y) :
    worse habit act := measure habit act duration

/-- I-II.71.3, ad 1. In agents whose acts pass away, the habit lasts longer. The accidental difference of duration does not transfer to the order of moral actuality. -/
theorem the_duration_of_a_disposition_and_the_moral_actuality_of_its_exercise_can_have_opposite_orders
    {D : Type}
    (habit act : D)
    (outlasts worseByActuality : D → D → Prop)
    (duration : outlasts habit act)
    (actuality : worseByActuality act habit)
    (strict : ∀ x y, worseByActuality x y → ¬ worseByActuality y x) :
    (outlasts habit act ∧ worseByActuality act habit) ∧ ¬ (∀ x y, outlasts x y → worseByActuality x y) := ⟨⟨duration,actuality⟩,fun all => strict act habit actuality (all habit act duration)⟩

/-- I-II.71.3, arg. 2. The objection counts many evils in the habit because it can give rise to them. The reply asks in what mode they are present. -/
theorem the_possibility_of_many_bad_acts_ranks_a_habit_as_many_actual_evils_only_given_a_transfer_from_power_to_act
    {D : Type}
    (habit : D)
    (canYieldMany containsActualMany worseThanOne : D → Prop)
    (causal : canYieldMany habit)
    (transfer : ∀ d, canYieldMany d → containsActualMany d)
    (comparison : ∀ d, containsActualMany d → worseThanOne d) :
    worseThanOne habit := comparison habit (transfer habit causal)

/-- I-II.71.3, ad 2. The virtual plurality in the capacity differs from a plurality in act. -/
theorem a_habit_can_be_capable_of_two_acts_while_neither_of_them_is_being_performed
    {H A : Type}
    (habit : H)
    (first second : A)
    (canProduce performing : H → A → Prop)
    (possible : canProduce habit first ∧ canProduce habit second)
    (idle : ¬ performing habit first ∧ ¬ performing habit second)
    (distinct : first ≠ second) :
    (first ≠ second ∧ canProduce habit first ∧ canProduce habit second) ∧ ¬ (∀ a, canProduce habit a → performing habit a) := ⟨⟨distinct,possible⟩,fun all => idle.1 (all first possible.1)⟩

/-- I-II.71.3, arg. 3. The objection compares cause and effect without distinguishing efficient and final causal descriptions. -/
theorem taking_every_cause_as_prior_in_moral_specification_would_give_the_productive_habit_priority_over_its_act
    {D : Type}
    (habit act : D)
    (produces priorInValue : D → D → Prop)
    (source : produces habit act)
    (rule : ∀ x y, produces x y → priorInValue x y) :
    priorInValue habit act := rule habit act source

/-- I-II.71.3, ad 3. The two orders run in opposite directions because they concern different kinds of cause. -/
theorem a_habit_can_be_efficient_cause_of_an_act_while_that_act_supplies_the_end_by_which_the_habit_is_evaluated
    {D : Type}
    (habit act : D)
    (produces givesEnd measures : D → D → Prop)
    (efficient : produces habit act)
    (finalCause : givesEnd act habit)
    (goodness : ∀ x y, givesEnd x y → measures x y) :
    produces habit act ∧ measures act habit := ⟨efficient,goodness act habit finalCause⟩

/-- I-II.71.3, s. c.. The text compares liability for an action with a disposition that produces no action; its test is a moral judgment about the respect in which liability is grounded. -/
theorem the_different_judgments_about_a_committed_deed_and_an_unexercised_habit_support_the_priority_of_the_deed_under_the_counterauthoritys_criterion
    {D : Type}
    (deed idleHabit : D)
    (answerable : D → Prop)
    (worseUnderThisTest : D → D → Prop)
    (asymmetry : answerable deed ∧ ¬ answerable idleHabit)
    (measure : ∀ x y, answerable x → ¬ answerable y → worseUnderThisTest x y) :
    worseUnderThisTest deed idleHabit ∧ deed ≠ idleHabit := ⟨measure deed idleHabit asymmetry.1 asymmetry.2,fun eq => asymmetry.2 (eq ▸ asymmetry.1)⟩

/-- I-II.71.3, co.. Aquinas places habit between bare power and act. The second argument gives the reason the act is the measure of the habit’s moral character. -/
theorem the_act_measures_the_habit_that_is_named_bad_from_its_inclination_toward_that_act
    {D : Type}
    (habit act : D)
    (inclines denominator priorInBadness : D → D → Prop)
    (direction : inclines habit act)
    (specification : ∀ h a, inclines h a → denominator a h)
    (priority : ∀ a h, denominator a h → priorInBadness a h) :
    denominator act habit ∧ priorInBadness act habit := ⟨specification habit act direction,Aquinas.MoralVice.the_act_gives_the_habit_its_moral_character inclines denominator priorInBadness habit act direction specification priority⟩

/-- I-II.71.4, arg. 1. The first objection transfers opposition to good action to opposition to the retained habit. -/
theorem incompatibility_of_contraries_would_exclude_the_habit_only_if_the_bad_act_were_its_direct_contrary
    {P : Type}
    (person : P)
    (sin retainedVirtue : P → Prop)
    (act : sin person)
    (unqualified : ∀ p, sin p → ¬ retainedVirtue p) :
    ¬ retainedVirtue person := unqualified person act

/-- I-II.71.4, ad 1. A habit may remain unexercised. The contradiction is between opposed acts under the same respect. -/
theorem a_bad_act_excludes_the_opposite_good_act_while_the_person_can_still_possess_a_habit_whose_exercise_was_omitted
    {P : Type}
    (person : P)
    (sinfulAct goodAct acquiredHabit : P → Prop)
    (caseOfFailure : sinfulAct person ∧ acquiredHabit person)
    (contraries : ∀ p, sinfulAct p → ¬ goodAct p) :
    (acquiredHabit person ∧ ¬ goodAct person) ∧ ¬ (∀ p, acquiredHabit p → goodAct p) := by
  have n := contraries person caseOfFailure.1
  exact ⟨⟨caseOfFailure.2,n⟩,fun all => n (all person caseOfFailure.2)⟩

/-- I-II.71.4, arg. 2. The argument transfers vice’s incompatibility with virtue to the act judged worse. -/
theorem increasing_badness_would_preserve_incompatibility_only_on_a_monotonicity_assumption
    {D : Type}
    (vice act : D)
    (excludesVirtue : D → Prop)
    (worse : D → D → Prop)
    (opposition : excludesVirtue vice)
    (greater : worse act vice)
    (monotone : ∀ x y, worse x y → excludesVirtue y → excludesVirtue x) :
    excludesVirtue act := monotone act vice greater opposition

/-- I-II.71.4, ad 2. A direct opposition at one level leaves open coexistence across the two levels. -/
theorem the_corresponding_pairs_are_vice_and_virtue_as_habits_and_contrary_actions_as_acts
    {P : Type}
    (person : P)
    (vicious virtuousHabit sinfulAct goodAct : P → Prop)
    (caseOfFailure : virtuousHabit person ∧ sinfulAct person)
    (dispositions : ∀ p, virtuousHabit p → ¬ vicious p)
    (acts : ∀ p, sinfulAct p → ¬ goodAct p) :
    (virtuousHabit person ∧ ¬ vicious person) ∧ (sinfulAct person ∧ ¬ goodAct person) := ⟨⟨caseOfFailure.1,dispositions person caseOfFailure.1⟩,caseOfFailure.2,acts person caseOfFailure.2⟩

/-- I-II.71.4, arg. 3. The objection applies the principle for natural production to a power whose operative disposition is exercised voluntarily. -/
theorem a_necessary_operation_of_an_intact_natural_power_would_exclude_failure_in_a_rational_action_only_by_analogy
    {P : Type}
    (agent : P)
    (intact error : P → Prop)
    (naturalTransfer : ∀ p, intact p → ¬ error p)
    (failure : error agent) :
    ¬ intact agent := fun h => naturalTransfer agent h failure

/-- I-II.71.4, ad 3. A natural power under the stated conditions has a necessary effect. A voluntary habit can remain in a subject who does not apply it on this occasion. -/
theorem the_difference_between_a_necessary_effect_and_a_voluntary_exercise_limits_the_natural_analogy
    {P : Type}
    (rational natural : P)
    (intact suitableAct necessary : P → Prop)
    (nature : intact natural ∧ necessary natural)
    (reason : intact rational ∧ ¬ suitableAct rational)
    (law : ∀ p, necessary p → intact p → suitableAct p) :
    suitableAct natural ∧ ¬ necessary rational := ⟨law natural nature.2 nature.1,fun h => reason.2 (law rational h reason.1)⟩

/-- I-II.71.4, s. c.. Aristotle’s moral account concerns repeated activity. The use of symmetry here is qualified by the different case of a virtue whose cause is lost. -/
theorem the_analogy_between_generation_and_destruction_by_contrary_practices_excludes_the_loss_of_an_acquired_virtue_by_one_act
    {H : Type}
    (acquired : H)
    (oneActCreates oneActDestroys : H → Prop)
    (formation : ¬ oneActCreates acquired)
    (symmetry : ∀ h, oneActDestroys h → oneActCreates h) :
    ¬ oneActDestroys acquired := fun h => formation (symmetry acquired h)

/-- I-II.71.4, co.. The loss of charity removes the form by which faith is perfect and the root of the infused moral virtues. A retained assent is therefore distinguished from formed faith. -/
theorem a_mortal_fault_can_leave_the_habit_of_assent_while_excluding_formed_faith_and_infused_moral_virtue
    {P : Type}
    (person : P)
    (mortal charity infused assents rightlyWills formed : P → Prop)
    (fault : mortal person)
    (aversion : ∀ p, mortal p → ¬ charity p)
    (connection : ∀ p, infused p → charity p)
    (belief : assents person)
    (form : ∀ p, formed p → rightlyWills p)
    (will : ∀ p, rightlyWills p → charity p) :
    (assents person ∧ ¬ formed person) ∧ ¬ infused person := ⟨Aquinas.MoralVirtueConnection.unformed_faith_lacks_the_perfection_of_virtue assents charity rightlyWills formed person belief (aversion person fault) form will,Aquinas.MoralVice.mortal_sin_excludes_virtue_depending_on_charity mortal charity infused person fault aversion connection⟩

end Aquinas.HabitActAndTheLossOfAnInfusedVirtue
