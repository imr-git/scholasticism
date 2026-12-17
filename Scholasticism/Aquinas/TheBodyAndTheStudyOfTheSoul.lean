import Scholasticism.Aquinas.HumanKnowledge
import Scholasticism.Aquinas.VitalPowers

namespace Aquinas.TheBodyAndTheStudyOfTheSoul

/-- I.75 prologue with I.75.4. Theology studies the body under its relation to the soul. Sensation gives a relevant operation whose actual subject is the living human being. -/
theorem theological_inquiry_into_a_bodily_operation_can_presuppose_the_composite_subject_that_performs_it {Bearer Topic : Type}
    (person soul : Bearer)
    (seeing other : Topic)
    (carries : Bearer → Topic → Prop)
    (bearsOnUnion selectedHere : Topic → Prop)
    (actualSight : carries person seeing)
    (notSoulAlone : ¬ carries soul seeing)
    (livingOperation : ∀ t, carries person t → ¬ carries soul t → bearsOnUnion t)
    (scope : ∀ t, selectedHere t ↔ bearsOnUnion t)
    (otherRespect : ¬ bearsOnUnion other) :
    person ≠ soul ∧ selectedHere seeing ∧ ¬ selectedHere other := by
  have distinct := Aquinas.Prima.the_subject_of_sensation_is_more_than_the_soul_alone Bearer Topic person soul seeing carries actualSight notSoulAlone
  exact ⟨distinct, (scope _).mpr (livingOperation _ actualSight notSoulAlone), fun claim => otherRespect ((scope _).mp claim)⟩

/-- I.78 prologue. The special theological focus on intellectual and appetitive powers has prerequisites in sensation. I.84.7 and I.78.4 give separate cases and separate reasons for dependence. -/
theorem retained_sensible_forms_supply_prerequisites_for_understanding_and_for_pursuing_an_absent_good {Object Subject : Type}
    (learner seeker : Subject)
    (nature food : Object)
    (understands considersInParticular turnsToImage : Subject → Object → Prop)
    (pursues present represented retained : Subject → Object → Prop)
    (thinking : understands learner nature)
    (embodied : ∀ x f, understands x f → considersInParticular x f)
    (access : ∀ x f, considersInParticular x f → turnsToImage x f)
    (seeking : pursues seeker food)
    (absent : ¬ present seeker food)
    (guidance : ∀ x o, pursues x o → represented x o)
    (memory : ∀ x o, represented x o → ¬ present x o → retained x o) :
    turnsToImage learner nature ∧ retained seeker food ∧ ¬ (∀ x f, represented x f → present x f) := by
  have imageUsed := Aquinas.Prima.embodied_understanding_requires_a_return_to_phantasms Subject Object learner nature understands considersInParticular turnsToImage thinking embodied access
  have remembered := Aquinas.Prima.pursuing_an_absent_object_requires_more_than_current_sensation Subject Object seeker food pursues present represented retained seeking absent guidance memory
  exact ⟨imageUsed, remembered, fun claim => absent (claim _ _ (guidance _ _ seeking))⟩

end Aquinas.TheBodyAndTheStudyOfTheSoul
