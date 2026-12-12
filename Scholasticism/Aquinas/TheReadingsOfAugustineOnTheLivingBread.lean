import Scholasticism.Lombard.EucharisticSignsAndParticipationArguments

namespace Aquinas.TheReadingsOfAugustineOnTheLivingBread

/-- III.80.3, arg. 1. The personal pronoun in the argument continues to refer to Christ under both the living bread wording used by Aquinas and the bread and wine wording printed in Lombard. Their distinct textual predicates cannot determine a distinct personal object of the inward eating. -/
theorem the_two_forms_of_the_bread_clause_leave_the_believer_related_to_the_same_person_in_the_spiritual_reading
    {R P : Type}
    (aquinas lombard : R)
    (christ : P)
    (believes eats : R → P)
    (namesWine : R → Prop)
    (first : believes aquinas = christ)
    (second : believes lombard = christ)
    (exegesis : ∀ r, eats r = believes r)
    (living : ¬ namesWine aquinas)
    (twoNames : namesWine lombard) :
    (eats aquinas = christ ∧ eats lombard = christ) ∧ ¬ (∀ r s, eats r = eats s → (namesWine r ↔ namesWine s)) := by
  have readings := Lombard.the_person_named_as_the_one_believed_in_and_eaten_remains_christ_under_both_readings_of_the_bread_clause aquinas lombard christ believes eats namesWine first second exegesis living twoNames
  exact ⟨readings.1,readings.2.2⟩

end Aquinas.TheReadingsOfAugustineOnTheLivingBread
