import Scholasticism.Aquinas.TheBeginningOfPrideAndTheBeginningOfSin
import Scholasticism.Aquinas.MotivesAndTheThreeOrdersOfHumanAction

namespace Aquinas.PrideAsBeginningAndTheRootNamedInTimothy

/-- I-II.72.3 s.c. The Latin and Greek statements about a beginning point in different directions. In a relation of origin one direction does not entail its converse. -/
theorem reversing_the_order_of_pride_and_sin_changes_the_premise_available_from_sirach 
    {A : Type} (pride fault : A) (apart : pride ≠ fault) :
    ∃ begins : A → A → Prop, begins fault pride ∧ ¬ begins pride fault ∧
      ¬ (∀ x y, begins x y → begins y x) := by
  obtain ⟨begins, greek, reverse⟩ := TheBeginningOfPrideAndTheBeginningOfSin.the_direction_from_pride_to_fault_in_aquinass_latin_does_not_follow_from_naming_sin_as_prides_beginning_in_the_greek_clause
    pride fault apart
  exact ⟨begins, greek, reverse, fun all => reverse (all fault pride greek)⟩

/-- I-II.72.3 s.c. and co. Distinguish a common source from the proximate object. Even two agreed common roots under different descriptions fail separately to discriminate between two kinds. -/
theorem a_common_beginning_does_not_specify_the_kind_of_fault_chosen
    {A C K : Type} (x y : A) (pride cupidity : C) (byBeginning byRoot : A → C) (kind : A → K)
    (latin : ∀ a, byBeginning a = pride) (apostolic : ∀ a, byRoot a = cupidity)
    (different : kind x ≠ kind y) :
    ¬ (∀ a b, byBeginning a = byBeginning b → kind a = kind b) ∧
    ¬ (∀ a b, byRoot a = byRoot b → kind a = kind b) := by
  exact ⟨MotivesAndTheThreeOrdersOfHumanAction.a_common_root_of_distinct_faults_refutes_classification_by_that_root_alone
    x y pride byBeginning kind latin different,
    MotivesAndTheThreeOrdersOfHumanAction.a_common_root_of_distinct_faults_refutes_classification_by_that_root_alone
    x y cupidity byRoot kind apostolic different⟩

/-- I-II.72.3 s.c. The Greek Pauline term explicitly names money. The wider sense of cupidity requires its own interpretive premise to apply to every disordered object desired. -/
theorem loving_money_can_be_a_species_of_desire_without_every_desire_being_love_of_money
    {X : Type} (wants : X → Prop) (wealth praise : X) (apart : praise ≠ wealth)
    (desires : wants wealth ∧ wants praise) :
    (∃ x, wants x ∧ x = wealth) ∧ (∃ x, wants x ∧ x ≠ wealth) ∧
    ¬ (∀ x, wants x → x = wealth) := by
  exact ⟨⟨wealth,desires.1,rfl⟩, ⟨praise,desires.2,apart⟩, fun all => apart (all praise desires.2)⟩

end Aquinas.PrideAsBeginningAndTheRootNamedInTimothy
