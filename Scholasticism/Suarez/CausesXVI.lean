import Aesop

namespace Suarez.Causes

/-- DM XVI.1, §§4, 9–10, 21–24. Warmth makes a body warm through its union with the body. Suárez
    distinguishes a property with some reality of its own from a mode, which is itself a way its
    bearer is. Simply acquiring a description through a change elsewhere supplies neither sort of
    internal modification. -/
theorem dm_16_01_accidental_information {α : Type u}
    (propertyUnitedToBearer directlyModifiesBearer makesAnInternalDifferenceTo : α → α → Prop)
    (f mode label s : α)
    (full : propertyUnitedToBearer f s)
    (modal : directlyModifiesBearer mode s)
    (external : ¬ propertyUnitedToBearer label s ∧ ¬ directlyModifiesBearer label s)
    (formal : ∀ x, makesAnInternalDifferenceTo x s ↔ propertyUnitedToBearer x s ∨ directlyModifiesBearer x s) :
    makesAnInternalDifferenceTo f s ∧ makesAnInternalDifferenceTo mode s ∧ ¬ makesAnInternalDifferenceTo label s := by
  aesop

/-- DM XVI.2, §§2–6, 12–18. When an action produces a property in an existing subject, that
    property depends on the subject both to come into existence and to continue existing there.
    Suárez calls this production from the subject eduction. It can require divine power if it
    exceeds the subject’s natural capacities. A separately created property and a property
    arising together with its bearer require distinct accounts. -/
theorem dm_16_02_eduction_of_accidents {α : Type u}
    (properProductionIn dependsInBecoming dependsInBeing producedFromSubject : α → α → Prop)
    (createdFromNothing : α → Prop)
    (f s : α)
    (production : properProductionIn f s)
    (dependence : properProductionIn f s → dependsInBecoming f s ∧ dependsInBeing f s)
    (eduction : properProductionIn f s ∧ dependsInBecoming f s ∧ dependsInBeing f s → producedFromSubject f s)
    (creation : createdFromNothing f → ¬ dependsInBecoming f s) :
    producedFromSubject f s ∧ ¬ createdFromNothing f := by
  aesop

/-- DM XVI.2, §§12–16, 18. Even a property that only divine power can produce in a subject is
    produced from that subject when the action presupposes it. An action that creates a property
    separately presupposes no bearer. A property that arises together with its bearer also need
    not have a separate action of production. -/
theorem dm_16_02_separated_and_concreated_accidents {α : Type u}
    (producedInSubjectBeyondNaturalPower presupposesSubject : α → α → Prop)
    (drawnFromSubjectByDistinctAction createdOutsideAllSubjects : α → Prop)
    (grace separate s : α)
    (reception : producedInSubjectBeyondNaturalPower grace s)
    (subject : producedInSubjectBeyondNaturalPower grace s → presupposesSubject grace s)
    (eduction : producedInSubjectBeyondNaturalPower grace s → drawnFromSubjectByDistinctAction grace)
    (creation : ∀ x, createdOutsideAllSubjects x → ¬ (∃ y, presupposesSubject x y))
    (separation : createdOutsideAllSubjects separate)
    (requirement : drawnFromSubjectByDistinctAction separate → (∃ y, presupposesSubject separate y)) :
    drawnFromSubjectByDistinctAction grace ∧ ¬ createdOutsideAllSubjects grace ∧ ¬ drawnFromSubjectByDistinctAction separate := by
  aesop

end Suarez.Causes
