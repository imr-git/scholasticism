import Scholasticism.Aquinas.MoralOriginalDisorder

namespace Aquinas.MoralOriginalSubject

/-- I-II.83.1. Instrumental transmission differs from the ability to be a subject of culpability. -/
theorem transmission_by_the_body_does_not_make_flesh_a_subject_of_fault
    {P : Type}
    (transmits subjectOfFault capableOfFault : P → Prop)
    (flesh : P)
    (instrument : transmits flesh)
    (faculty : ¬ capableOfFault flesh)
    (subjectRule : ∀ x, subjectOfFault x → capableOfFault x) :
    transmits flesh ∧ ¬ subjectOfFault flesh := ⟨instrument, fun h => faculty (subjectRule flesh h)⟩

/-- I-II.83.2. A disorder caused by origin belongs first to that which generation reaches immediately, the soul in its essence. -/
theorem origin_first_reaches_the_soul_as_form_of_the_body
    {P : Type}
    (formOfBody firstReached primarySubject : P → Prop)
    (essence : P)
    (form : formOfBody essence)
    (generation : ∀ x, formOfBody x → firstReached x)
    (subjectRule : ∀ x, firstReached x → primarySubject x) :
    primarySubject essence := subjectRule essence (generation essence form)

/-- I-II.83.3. Regarding the tendency to act, the will is prior among powers even though the essence is prior as subject of inherence. -/
theorem priority_among_powers_follows_priority_of_inclination
    {P : Type}
    (firstInclination firstPower primaryInherence : P → Prop)
    (will essence : P)
    (source : firstInclination will)
    (order : ∀ p, firstInclination p → firstPower p)
    (inherence : primaryInherence essence) :
    firstPower will ∧ primaryInherence essence := ⟨order will source, inherence⟩

/-- I-II.83.4. Aquinas calls the powers involved in generation especially affected under the description of passing a defect onward. -/
theorem transmissive_language_specially_designates_powers_of_generation
    {P : Type}
    (participates transmits speciallyNamed : P → Prop)
    (power : P)
    (office : participates power)
    (communication : ∀ x, participates x → transmits x)
    (usage : ∀ x, transmits x → speciallyNamed x) :
    speciallyNamed power := usage power (communication power office)

end Aquinas.MoralOriginalSubject
