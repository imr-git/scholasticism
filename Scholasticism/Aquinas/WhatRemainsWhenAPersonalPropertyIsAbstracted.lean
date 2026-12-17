import Scholasticism.Aquinas.AssumingPerson
import Scholasticism.Aquinas.PersonalPredication

namespace Aquinas.WhatRemainsWhenAPersonalPropertyIsAbstracted

/-- III.3.3 arg. 3 and ad 3 using I.40.3. A mode of consideration may apprehend the nature while omitting paternity. Constitution of the personal account entails that it then omits the Father precisely as Father. This leaves an object of thought. -/
theorem paternity_is_required_to_consider_the_father_as_father_but_the_nature_can_still_be_understood {Consideration : Type}
    (graspsFather graspsPaternity knowsEssence hasObject : Consideration → Prop)
    (constitution : ∀ k, graspsFather k → graspsPaternity k)
    (abstracts : ∃ k, knowsEssence k ∧ ¬ graspsPaternity k)
    (object : ∀ k, knowsEssence k → hasObject k) :
    (∃ k, knowsEssence k ∧ hasObject k ∧ ¬ graspsFather k) ∧ ¬ (∀ k, ¬ graspsFather k → ¬ hasObject k) := by
  obtain ⟨k,n,f⟩ := Aquinas.Prima.removing_the_constitutive_property_removes_the_personal_account Consideration graspsFather graspsPaternity knowsEssence constitution abstracts
  have o := object _ n
  exact ⟨⟨k,n,o,f⟩,fun all => all _ f o⟩

/-- III.3.3 arg. 1 and ad 1. A body without the colour required for its visibility would not be visible. Abstracting from mention of the colour leaves open both its presence and the visibility of the body. The analogy needs the stronger antecedent. -/
theorem not_noticing_a_colour_and_lacking_the_colour_required_for_visibility_are_different {Thing : Type}
    (body : Thing)
    (coloured visible attendsColour : Thing → Prop)
    (physical : ∀ b, visible b → coloured b)
    (seen : visible body)
    (omitted : ¬ attendsColour body) :
    (coloured body ∧ ¬ attendsColour body) ∧ (∀ b, ¬ coloured b → ¬ visible b) ∧ ¬ (∀ b, ¬ attendsColour b → ¬ visible b) := by
  exact ⟨⟨physical _ seen,omitted⟩,fun b absent shown => absent (physical b shown),fun all => all _ omitted seen⟩

/-- III.3.3 s.c. In Luke the angel appeals to divine possibility. Aquinas adds a distinction between the power principle and the relations of paternity, procession and filiation. A consideration of power can then reach the possibility of the action without attending to those personal distinctions. -/
theorem omnipotence_as_the_principle_of_the_incarnation_remains_an_intelligible_attribute {Mode : Type}
    (consideration : Mode)
    (apprehendsPower attendsRelations graspsPossibility : Mode → Prop)
    (power : apprehendsPower consideration)
    (abstraction : ¬ attendsRelations consideration)
    (powerRule : ∀ m, apprehendsPower m → graspsPossibility m) :
    (graspsPossibility consideration ∧ ¬ attendsRelations consideration) ∧ ¬ (∀ m, graspsPossibility m → attendsRelations m) := by
  have possible := powerRule _ power
  exact ⟨⟨possible,abstraction⟩,fun all => abstraction (all _ possible)⟩

/-- III.3.3 co., ad 1–2. What is and that by which it is coincide in God. In the abstraction the nature is therefore considered as subsisting. Subsistence in an intellectual nature supplies the concept of a person and a possible personal term of union. -/
theorem a_subsisting_intellectual_nature_can_supply_a_personal_term_in_the_order_of_consideration {Object : Type}
    (divine : Object)
    (consideredEssence subsists intellectual personal possibleTerm : Object → Prop)
    (nature : consideredEssence divine)
    (simplicity : ∀ x, consideredEssence x → subsists x)
    (intellectualBeing : intellectual divine)
    (accountOfPerson : ∀ x, subsists x → intellectual x → personal x)
    (personalTerm : ∀ x, personal x → possibleTerm x) :
    subsists divine ∧ personal divine ∧ possibleTerm divine := by
  have s := simplicity _ nature
  have per := accountOfPerson _ s intellectualBeing
  exact ⟨s,per,personalTerm _ per⟩

/-- III.3.3 co. The divine personal relations are correlative. One-sided removal is impossible if paternity and filiation stand together, though a human concept of an essential attribute need not include either relational description. -/
theorem relations_requiring_one_another_cannot_be_removed_one_sidedly_in_reality {Mode Relation : Type}
    (paternity filiation : Relation)
    (present : Relation → Prop)
    (considers : Mode → Relation → Prop)
    (knowsWisdom : Mode → Prop)
    (conception : Mode)
    (correlation : present paternity ↔ present filiation)
    (wisdom : knowsWisdom conception)
    (abstracted : ¬ considers conception paternity ∧ ¬ considers conception filiation) :
    (¬ (present paternity ∧ ¬ present filiation) ∧ ¬ (present filiation ∧ ¬ present paternity)) ∧ (∃ m, knowsWisdom m ∧ ¬ considers m paternity ∧ ¬ considers m filiation) := by
  exact ⟨⟨fun h => h.2 (correlation.1 h.1),fun h => h.2 (correlation.2 h.1)⟩,⟨conception,wisdom,abstracted⟩⟩

end Aquinas.WhatRemainsWhenAPersonalPropertyIsAbstracted
