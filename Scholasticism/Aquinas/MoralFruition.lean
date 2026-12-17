import Scholasticism.Aquinas.MoralNecessity

namespace Aquinas.MoralFruition

/-- I-II.11.1. The delight in a last end belongs to the power whose object is the good. -/
theorem fruition_belongs_to_appetite
    {Act G : Type}
    (fruition appetitive : Act → Prop)
    (welcomes : Act → G → Prop)
    (endGood : G → Prop)
    (a : Act)
    (fruit : ∀ x, fruition x → ∃ g, endGood g ∧ welcomes x g)
    (delight : ∀ x g, endGood g → welcomes x g → appetitive x)
    (h : fruition a) :
    appetitive a := by
  obtain ⟨g, e, joy⟩ := fruit a h
  exact delight a g e joy

/-- I-II.11.2. A being can execute a movement to an end without the cognitive appetite required to enjoy it. -/
theorem execution_alone_does_not_amount_to_fruition
    {P : Type}
    (executes enjoys commands knows : P → Prop)
    (stone : P)
    (motion : executes stone)
    (senseless : ¬ knows stone)
    (appetite : ∀ x, enjoys x → commands x)
    (knowledge : ∀ x, commands x → knows x) :
    executes stone ∧ ¬ enjoys stone := ⟨motion, fun h => senseless (knowledge stone (appetite stone h))⟩

/-- I-II.11.3. A purely instrumental, intrinsically unpleasant medicine lacks the repose required of fruit. -/
theorem bitter_medicine_is_no_fruit
    {G : Type}
    (sweet quiets properlyEnjoyed : G → Prop)
    (bitterMedicine : G)
    (bitter : ¬ sweet bitterMedicine)
    (repose : ∀ g, properlyEnjoyed g → quiets g)
    (delight : ∀ g, quiets g → sweet g) :
    ¬ properlyEnjoyed bitterMedicine := fun h => bitter (delight bitterMedicine (repose bitterMedicine h))

/-- I-II.11.4. An end held in intention alone can be an object of imperfect enjoyment, while complete enjoyment requires possession. -/
theorem intended_and_possessed_fruit
    {G : Type}
    (heldAsLastInIntention possessed anticipatory complete : G → Prop)
    (g : G)
    (hope : heldAsLastInIntention g)
    (absent : ¬ possessed g)
    (intention : ∀ x, heldAsLastInIntention x → ¬ possessed x → anticipatory x)
    (actuality : ∀ x, complete x → possessed x) :
    anticipatory g ∧ ¬ complete g := ⟨intention g hope absent, fun h => absent (actuality g h)⟩

end Aquinas.MoralFruition
