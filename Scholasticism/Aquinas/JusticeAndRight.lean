import Scholasticism.Aquinas.PrudencePrecepts

namespace Aquinas.JusticeAndRight


/-- The external measure in a debt that admits payment in like units. -/
def MeetsDue (due delivered : Nat) : Prop := delivered = due

/-- II-II.57.1, co. A monetary instance isolates what can be assessed in the external work by reference to what is due to another. -/
theorem two_equal_performances_of_one_debt_have_the_same_external_measure
    (due first second : Nat) (one : MeetsDue due first) (other : MeetsDue due second) :
    first = second := one.trans other.symm

/-- II-II.57.2, co.. A private or public agreement can select one admissible performance as due when several were initially open. -/
theorem an_agreement_can_determine_an_equal_performance_where_nature_leaves_options
    {P : Type}
    (admissible fixedByAgreement dueByAgreement : P → Prop)
    (performance : P)
    (openOption : admissible performance)
    (agreement : fixedByAgreement performance)
    (convention : ∀ p, admissible p → fixedByAgreement p → dueByAgreement p) :
    dueByAgreement performance := convention performance openOption agreement

/-- II-II.57.3, co.. Aquinas distinguishes the consideration of a thing in itself from a judgment about the consequences that make an arrangement fitting for human life. -/
theorem reason_can_recognize_a_fitting_arrangement_through_its_consequences
    {A : Type}
    (fitInItself fitByConsequence recognizedByReason : A → Prop)
    (arrangement : A)
    (indeterminate : ¬ fitInItself arrangement)
    (consequences : fitByConsequence arrangement)
    (comparison : ∀ a, fitByConsequence a → recognizedByReason a) :
    recognizedByReason arrangement ∧ ¬ fitInItself arrangement := ⟨comparison arrangement consequences, indeterminate⟩

/-- II-II.57.4, co.. Aquinas distinguishes household and civic relations under the different descriptions by which one person stands toward another. -/
theorem the_relation_in_which_persons_are_considered_qualifies_the_kind_of_right
    {R K : Type}
    (orderOf : R → K)
    (household civic : R)
    (domesticOrder publicOrder : K)
    (domestic : orderOf household = domesticOrder)
    (political : orderOf civic = publicOrder)
    (distinction : domesticOrder ≠ publicOrder) :
    household ≠ civic := fun h => distinction (domestic.symm.trans ((congrArg orderOf h).trans political))

end Aquinas.JusticeAndRight
