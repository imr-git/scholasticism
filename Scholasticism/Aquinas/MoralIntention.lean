import Scholasticism.Aquinas.MoralFruition

namespace Aquinas.MoralIntention

/-- I-II.12.1. The power which directs subordinate powers to their end is the principal subject of intention. -/
theorem intention_belongs_to_directing_will
    {F : Type}
    (serves : F → F → Prop)
    (principallyIntends : F → Prop)
    (will faculty : F)
    (powers : ∀ f, f = will ∨ serves f will)
    (asMover : ∀ f g, principallyIntends f → ¬ serves f g)
    (primary : principallyIntends faculty) :
    faculty = will := (powers faculty).resolve_right (asMover faculty will primary)

/-- I-II.12.2. An intermediate station terminates one leg of a journey even though it is not the ultimate terminus. -/
theorem intermediate_end_can_be_intended
    {G : Type}
    (leg : G → G → Prop)
    (intendable : G → Prop)
    (start middle finish : G)
    (first : leg start middle)
    (nextLeg : leg middle finish)
    (terminus : ∀ x y, leg x y → intendable y)
    (different : middle ≠ finish) :
    intendable middle ∧ intendable finish ∧ middle ≠ finish := ⟨terminus start middle first, terminus middle finish nextLeg, different⟩

/-- I-II.12.3. Preparation of medicine and restoration of health can belong to one intention through the ordering of intermediate to final end. -/
theorem simultaneous_intentions
    {Act G : Type}
    (intends : Act → G → Prop)
    (aimsThrough : Act → G → G → Prop)
    (treatment : Act)
    (preparation health : G)
    (therapy : aimsThrough treatment preparation health)
    (means : ∀ a x y, aimsThrough a x y → intends a x)
    (endOfAction : ∀ a x y, aimsThrough a x y → intends a y)
    (distinct : preparation ≠ health) :
    ∃ x y, x ≠ y ∧ intends treatment x ∧ intends treatment y := ⟨preparation, health, distinct, means treatment preparation health therapy, endOfAction treatment preparation health therapy⟩

/-- I-II.12.4. A single act extends both to the object willed and to the end as its formal reason. -/
theorem one_movement_toward_means_under_end
    {Act G : Type}
    (willingFor : Act → G → G → Prop)
    (bearsOn : Act → G → Prop)
    (willing : Act)
    (medicine health : G)
    (decision : willingFor willing medicine health)
    (materialObject : ∀ a x y, willingFor a x y → bearsOn a x)
    (motive : ∀ a x y, willingFor a x y → bearsOn a y) :
    ∃ a, bearsOn a medicine ∧ bearsOn a health := ⟨willing, materialObject willing medicine health decision, motive willing medicine health decision⟩

/-- I-II.12.5. A brute is directed by instinct while lacking the rational ordering required for intention in the principal sense. -/
theorem animal_intends_as_moved
    {P : Type}
    (beast byInstinct directed principallyIntends orders rational : P → Prop)
    (b : P)
    (animal : beast b)
    (natural : ∀ x, beast x → byInstinct x)
    (movement : ∀ x, byInstinct x → directed x)
    (directing : ∀ x, principallyIntends x → orders x)
    (order : ∀ x, orders x → rational x)
    (brute : ∀ x, beast x → ¬ rational x) :
    directed b ∧ ¬ principallyIntends b := ⟨movement b (natural b animal), fun h => brute b animal (order b (directing b h))⟩

end Aquinas.MoralIntention
