import Scholasticism.Aquinas.Creation
import Scholasticism.Lombard.BaptismalMinistryAndConfirmationArguments

namespace Aquinas.Prima

/-- ST I.45.5 co. [30358]. The axe cuts wood while the principal artisan
gives the wood the form of a bench. Aquinas generalizes from the instrument’s
proper dispositive operation to the need for a subject on which it operates. -/
theorem a_dispositive_instrument_needs_a_subject_for_its_proper_operation
    {Agent Operation Matter : Type}
    (instrumental : Agent → Prop) (disposesBy : Agent → Operation → Prop)
    (usesSubject : Agent → Matter → Prop)
    (properOperation : ∀ a, instrumental a → ∃ op, disposesBy a op)
    (presupposition : ∀ a op, disposesBy a op → ∃ m, usesSubject a m) :
    ∀ a, instrumental a → ∃ m, usesSubject a m := by
  intro a instrument
  obtain ⟨op, disposition⟩ := properOperation a instrument
  exact presupposition a op disposition

/-- ST I.45.5 co. [30358] explicitly identifies Sentences IV.5 as the
Master’s account of creation by ministry. The first implication interprets
that proposal without asserting actual delegation. The second supplies
Aquinas’s reason for rejecting even its possibility. -/
theorem aquinas_excludes_lombards_possible_creative_ministry_on_the_dispositive_account_of_instruments
    {Order Agent Operation Matter : Type}
    (god servant : Agent) (author : Order → Agent)
    (worksThrough : Order → Agent → Agent → Prop)
    (creates instrumental : Order → Agent → Prop)
    (disposesBy : Order → Agent → Operation → Prop)
    (usesSubject : Order → Agent → Matter → Prop)
    (distinct : servant ≠ god)
    (authorship : ∀ w a m, worksThrough w a m → author w = a)
    (ministerReading : ∀ w a, Lombard.ServesInCreation author worksThrough w a →
      creates w a ∧ instrumental w a)
    (modes : ∀ w a, creates w a → a = author w ∨ instrumental w a)
    (fromNothing : ∀ w a m, creates w a → ¬ usesSubject w a m)
    (presupposition : ∀ w a op, disposesBy w a op → ∃ m, usesSubject w a m) :
    ((∃ w, worksThrough w god servant) →
      ∃ w, author w = god ∧ creates w servant ∧ instrumental w servant ∧
        (∀ m, ¬ usesSubject w servant m)) ∧
    ((∀ w a, instrumental w a → ∃ op, disposesBy w a op) →
      ¬ (∃ w, worksThrough w god servant)) := by
  have proposal (possible : ∃ w, worksThrough w god servant) :
      ∃ w, author w = god ∧ creates w servant ∧ instrumental w servant ∧
        (∀ m, ¬ usesSubject w servant m) := by
    obtain ⟨w, source, ministry, _⟩ :=
      Lombard.lombards_possible_creation_through_a_minister_preserves_the_divine_author
        god servant author worksThrough distinct authorship possible
    obtain ⟨creative, instrumentalRole⟩ := ministerReading w servant ministry
    exact ⟨w, source, creative, instrumentalRole, fun m => fromNothing w servant m creative⟩
  refine ⟨proposal, ?_⟩
  intro properOperation possible
  obtain ⟨w, source, creative, _, _⟩ := proposal possible
  have requiresSubject := a_dispositive_instrument_needs_a_subject_for_its_proper_operation
    (instrumental w) (disposesBy w) (usesSubject w) (properOperation w) (presupposition w)
  have soleCreator := creation_excludes_an_independently_creating_instrument
    Agent Matter god (creates w) (fun a => a = author w) (instrumental w) (usesSubject w)
    (modes w) (fun _ principal _ => principal.trans source) requiresSubject (fromNothing w)
  exact distinct (soleCreator servant creative)

end Aquinas.Prima
