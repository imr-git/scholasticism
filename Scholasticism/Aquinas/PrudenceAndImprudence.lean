import Scholasticism.Aquinas.PrudenceGiftOfCounsel

namespace Aquinas.PrudenceAndImprudence

/-- II-II.53.1, co.. A person for whom the exercise of prudence is not yet due distinguishes bare negation from a culpable privation. -/
theorem a_bare_absence_of_prudence_can_lack_the_conditions_of_fault
    {P : Type}
    (lacksPrudence dueToExercise culpablyImprudent : P → Prop)
    (child : P)
    (absence : lacksPrudence child)
    (notYetDue : ¬ dueToExercise child)
    (deprivation : ∀ p, culpablyImprudent p → dueToExercise p) :
    lacksPrudence child ∧ ¬ culpablyImprudent child := ⟨absence, fun h => notYetDue (deprivation child h)⟩

/-- II-II.53.2, co.. The common category of imprudence permits further distinctions by failure of counsel, judgment, or command. -/
theorem a_common_disorder_can_have_a_distinct_failure_at_each_practical_stage
    {F S : Type}
    (stage : F → S)
    (rashness inconsideration : F)
    (counsel judgmentStage : S)
    (inquiry : stage rashness = counsel)
    (decision : stage inconsideration = judgmentStage)
    (stages : counsel ≠ judgmentStage) :
    rashness ≠ inconsideration := fun h => stages (inquiry.symm.trans ((congrArg stage h).trans decision))

/-- II-II.53.3, co.. The physical image of falling past intermediate steps explains precipitate action when relevant stages of deliberation are bypassed. -/
theorem rushing_past_a_required_stage_defeats_due_counsel
    {A S : Type}
    (needed examined : A → S → Prop)
    (dulyCounselled : A → Prop)
    (act : A)
    (step : S)
    (relevance : needed act step)
    (skipped : ¬ examined act step)
    (dueProcess : ∀ a s, dulyCounselled a → needed a s → examined a s) :
    ¬ dulyCounselled act := fun h => skipped (dueProcess act step h relevance)

/-- II-II.53.4, co.. Neglect of a relevant point of consideration can defeat a well-grounded judgment without denying that inquiry occurred. -/
theorem disregarding_a_required_fact_can_spoil_judgment_even_after_inquiry
    {A : Type}
    (inquiryOccurred attendsToFact wellGrounded : A → Prop)
    (act : A)
    (counsel : inquiryOccurred act)
    (neglect : ¬ attendsToFact act)
    (assessment : ∀ a, wellGrounded a → attendsToFact a) :
    inquiryOccurred act ∧ ¬ wellGrounded act := ⟨counsel, fun h => neglect (assessment act h)⟩

/-- II-II.53.5, co. Withdrawal from a formed resolution leaves counsel and judgment intact while preventing the subsequent act of command. -/
theorem inconstancy_can_interrupt_the_process_after_a_settled_judgment
    (p : PrudenceInAction.PracticalProcess) (withdrawing : Prop)
    (formedResolution : p.counselled ∧ p.judged) (abandons : withdrawing)
    (opposition : withdrawing → ¬ p.commanded) :
    p.judged ∧ ¬ PrudenceInAction.Applied p :=
  ⟨formedResolution.2, fun applied => opposition abandons applied.2.2⟩

/-- II-II.53.6, co.. The attention argument used for intellectual faults applies to a practical comparison interrupted by an absorbing pleasure. -/
theorem capture_by_sensible_pleasure_can_impede_practical_judgment
    {A : Type}
    (absorbed availableAttention deliberate : A → Prop)
    (episode : A)
    (pleasure : absorbed episode)
    (capture : ∀ a, absorbed a → ¬ availableAttention a)
    (comparison : ∀ a, deliberate a → availableAttention a) :
    ¬ deliberate episode := FaithIntellectualFaults.preoccupation_can_impede_intellectual_abstraction absorbed availableAttention deliberate episode pleasure capture comparison

end Aquinas.PrudenceAndImprudence
