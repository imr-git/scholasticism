import Scholasticism.Aquinas.JusticeAndLife

namespace Aquinas.JusticeAndBodilyGoods

/-- II-II.65.1, co.. Aquinas treats the preservation of a healthy bodily part as contributing to the good of the whole, a ground against needless injury. -/
theorem the_usual_good_of_a_part_is_measured_in_relation_to_bodily_integrity
    {B : Type}
    (healthy supportsWhole mayInjurePurposelessly : B → Prop)
    (memberPart : B)
    (integrity : healthy memberPart)
    (function : ∀ b, healthy b → supportsWhole b)
    (protection : ∀ b, supportsWhole b → ¬ mayInjurePurposelessly b) :
    ¬ mayInjurePurposelessly memberPart := protection memberPart (function memberPart integrity)

/-- II-II.65.2, co.. An occurrence of pain can leave a bodily member intact, so the two kinds of harm Aquinas compares are distinguishable. -/
theorem pain_and_impairment_of_integrity_are_distinct_kinds_of_injury
    {A : Type}
    (painful impairsIntegrity : A → Prop)
    (event : A)
    (pain : painful event)
    (integrity : ¬ impairsIntegrity event) :
    ¬ (∀ a, painful a → impairsIntegrity a) := fun h => integrity (h event pain)

/-- II-II.65.3, co.. Aquinas counts freedom of movement among bodily goods, distinct from bodily integrity and sensory comfort. -/
theorem loss_of_freedom_of_movement_is_a_distinct_bodily_deprivation
    {P : Type}
    (physicalIntegrity freeMovement : P → Prop)
    (detained : P)
    (intact : physicalIntegrity detained)
    (libertyLost : ¬ freeMovement detained) :
    ¬ (∀ p, physicalIntegrity p → freeMovement p) := fun h => libertyLost (h detained intact)

/-- II-II.65.4, co.. When a relative is also wronged through harm to someone they love, the original event can affect more than one person. -/
theorem an_injury_can_reach_a_second_person_through_a_relationship
    {A P : Type}
    (injuredBy : P → A → Prop)
    (person relative : P)
    (event : A)
    (immediate : injuredBy person event)
    (relational : injuredBy relative event)
    (distinct : person ≠ relative) :
    ∃ p q, injuredBy p event ∧ injuredBy q event ∧ p ≠ q := ⟨person, relative, immediate, relational, distinct⟩

end Aquinas.JusticeAndBodilyGoods
