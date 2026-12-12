import Scholasticism.Aquinas.TheAuthorityForCallingChristCreated
import Scholasticism.Lombard.CreationAndImpeccabilityArguments

namespace Aquinas.AssumingHumanityAndQualifyingCreation

/-- ST III.16.8 s.c. (CT 47619), with Lombard III.11 c.2, pl-l3d11c2-d1e183.
The created humanity supplies a witness to assumption. A created constituent
of divinity would give composition. A created Word would give self-production. -/
theorem the_word_assumes_something_created_while_the_arguments_from_agency_and_simplicity_exclude_two_other_readings
    {Being : Type} (word humanity : Being)
    (assumesNature constituent makes : Being → Being → Prop)
    (created composite : Being → Prop)
    (assumption : assumesNature word humanity) (flesh : created humanity)
    (composition : ∀ p x, constituent p x → created x → composite p)
    (simple : ¬ composite word) (agency : ∀ x, created x → makes word x)
    (noSelfProduction : ∀ x, ¬ makes x x) :
    (∃ x, assumesNature word x ∧ created x) ∧ ¬ created word ∧
      ¬ (∃ x, constituent word x ∧ created x) ∧
      ¬ (∀ x, assumesNature word x → constituent word x) := by
  have assumptionScope := Lombard.assuming_a_created_humanity_does_not_place_a_created_component_in_the_simple_divinity
    word humanity assumesNature constituent created composite assumption flesh composition simple
  have twoExclusions := TheAuthorityForCallingChristCreated.the_word_through_whom_creatures_are_made_cannot_undergo_his_own_making
    word created (fun p => ∃ x, constituent p x ∧ created x) composite makes agency
    noSelfProduction (fun p ⟨x, part, made⟩ => composition p x part made) simple
  exact ⟨assumptionScope.1, twoExclusions.1, twoExclusions.2, assumptionScope.2.2⟩

/-- ST III.16.8 ad 1 (CT 47621), with Lombard III.11 c.1, pl-l3d11c1-d1e120.
Recovering an omitted qualification fixes what the preacher intended. A hearer
can still take the unrestricted formula in a false divine sense. -/
theorem recovering_the_preachers_omitted_qualification_preserves_a_true_reading_and_explains_the_risk_of_the_bare_expression
    {Respect : Type} (human divine : Respect)
    (created possible intended explicitScope : Respect → Prop)
    (born : created human) (eternal : ¬ created divine) (alternative : possible divine)
    (qualification : ∀ r, explicitScope r ↔ r = human)
    (ellipsis : ∀ r, intended r ↔ explicitScope r) (distinct : divine ≠ human) :
    (∃ r, intended r ∧ created r) ∧ (∀ r, intended r → created r) ∧
      (possible divine ∧ ¬ intended divine) ∧ ¬ (∀ r, possible r → created r) := by
  have scope := Lombard.the_human_qualification_can_be_understood_in_a_shorter_utterance_without_expanding_its_intended_scope
    human divine explicitScope intended qualification ellipsis distinct
  have readings := TheAuthorityForCallingChristCreated.a_preachers_understood_qualification_can_be_true_while_a_second_reading_is_false
    human divine created possible intended born eternal alternative scope.1
    (fun r => (scope.2.1 r).1)
  exact ⟨readings.1, readings.2.1, ⟨alternative, scope.2.2⟩, readings.2.2⟩

end Aquinas.AssumingHumanityAndQualifyingCreation
