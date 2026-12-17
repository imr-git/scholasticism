import Scholasticism.Aquinas.MoralLoveCauses
import Scholasticism.Aquinas.MoralObjects

namespace Aquinas.WhatMakesTheBelovedAttractive

/-- I-II.27.1 arg. 1 and ad 1. Selecting an unjust means for its gain
can be explained by the good attributed to the means. The choice and the
gain it seeks leave that means evil without qualification. -/
theorem a_gain_sought_through_injustice_can_explain_a_choice_that_remains_evil
    {Person Act Benefit : Type} (lover : Person) (wrong : Act) (gain : Benefit)
    (chooses seemsSuitable appearsGood : Person → Act → Prop) (reallyGood : Act → Prop)
    (obtains : Act → Benefit → Prop) (wants : Person → Benefit → Prop)
    (motive : obtains wrong gain ∧ wants lover gain)
    (choice : chooses lover wrong) (evil : ¬ reallyGood wrong)
    (asSuitable : ∀ p a, chooses p a → seemsSuitable p a)
    (asGood : ∀ p a, seemsSuitable p a → appearsGood p a) :
    (∃ g, obtains wrong g ∧ wants lover g) ∧
    (appearsGood lover wrong ∧ ¬ reallyGood wrong) ∧
    ¬ (∀ p a, chooses p a → reallyGood a) := by
  have aspect := Aquinas.MoralObjects.apparent_good_as_object chooses seemsSuitable appearsGood
    reallyGood lover wrong asSuitable asGood choice evil
  exact ⟨⟨gain, motive⟩, aspect, fun all => evil (all lover wrong choice)⟩

/-- I-II.27.1 s.c. and co. Under the stated principles of receptive
appetite, removing the object's power to affect this appetite excludes
love of it in this very respect. This is necessity of an objective cause. -/
theorem an_object_lacking_power_to_move_this_appetite_cannot_elicit_its_love
    {Person Good : Type} (loves pleases goodFor moves : Person → Good → Prop)
    (liking : ∀ p g, loves p g → pleases p g)
    (connatural : ∀ p g, pleases p g → goodFor p g)
    (reception : ∀ p g, pleases p g → moves p g)
    (person : Person) (g : Good) (inert : ¬ moves person g) : ¬ loves person g := by
  intro h
  exact inert (Aquinas.MoralLoveCauses.goodness_is_objective_cause_of_love
    loves pleases goodFor moves person g liking connatural reception h).2

/-- I-II.27.1 arg. 2 and ad 2. What is avowed and the act of avowing
it occupy different positions in the explanation of friendly feeling. -/
theorem being_loved_for_avowing_a_fault_does_not_require_being_loved_for_the_fault
    {Aspect : Type} (avowal fault : Aspect) (excludesPretense lovedFor : Aspect → Prop)
    (candid : excludesPretense avowal) (contrast : ¬ excludesPretense fault)
    (motive : ∀ a, lovedFor a ↔ excludesPretense a) :
    lovedFor avowal ∧ ¬ lovedFor fault ∧ avowal ≠ fault := by
  exact ⟨(motive avowal).mpr candid, fun h => contrast ((motive fault).mp h),
    fun same => contrast (same ▸ candid)⟩

/-- I-II.27.1 arg. 3 and ad 3. Beauty adds an order to apprehension.
One and the same thing can please by being apprehended and in that
very case satisfy the more general account of resting appetite. -/
theorem the_same_good_can_please_through_apprehension_under_the_account_of_beauty
    {Thing : Type} (pleasesInKnowing pleasesAppetite : Thing → Prop) (song : Thing)
    (heard : pleasesInKnowing song) (rest : ∀ x, pleasesInKnowing x → pleasesAppetite x) :
    (∃ x, pleasesInKnowing x ∧ pleasesAppetite x) ∧
    ¬ (∀ x, pleasesInKnowing x → ¬ pleasesAppetite x) := by
  exact ⟨⟨song, heard, rest song heard⟩, fun rival => rival song heard (rest song heard)⟩

end Aquinas.WhatMakesTheBelovedAttractive
