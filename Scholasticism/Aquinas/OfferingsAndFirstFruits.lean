import Scholasticism.Aquinas.SacrificeAndSigns

namespace Aquinas.OfferingsAndFirstFruits

inductive OfferingUse where
  | consumedInRite | retainedForWorship | maintainsMinisters

def sacrificialUse : OfferingUse → Prop
  | .consumedInRite => True
  | .retainedForWorship | .maintainsMinisters => False

/-- II-II.86.1, co. A gift consumed in the rite and a gift retained for worship witness why sacrifice is a narrower class of offering. -/
theorem offered_goods_have_both_sacrificial_and_other_uses :
    (∃ u, sacrificialUse u) ∧ (∃ u, ¬ sacrificialUse u) :=
  ⟨⟨.consumedInRite, True.intro⟩, ⟨.retainedForWorship, id⟩⟩

/-- II-II.86.2, co.. Receipt of an offering by the minister as steward permits its allocation to a beneficiary distinct from the minister. -/
theorem entrusted_offerings_can_be_administered_for_the_poor
    {P G : Type}
    (administers receivesSupport : P → G → Prop)
    (minister beneficiary : P)
    (gift : G)
    (office : administers minister gift)
    (distribution : receivesSupport beneficiary gift)
    (distinct : minister ≠ beneficiary) :
    ∃ p q g, administers p g ∧ receivesSupport q g ∧ p ≠ q := ⟨minister, beneficiary, gift, office, distribution, distinct⟩

/-- II-II.86.3, co.. Aquinas applies the duty of supporting one’s parents as an impediment even when the thing is lawfully possessed. -/
theorem ownership_alone_cannot_authorize_a_gift_owed_for_a_parents_support
    {G : Type}
    (lawfullyPossessed owedForSupport mayOffer : G → Prop)
    (goods : G)
    (title : lawfullyPossessed goods)
    (priorDuty : owedForSupport goods)
    (duty : ∀ g, owedForSupport g → ¬ mayOffer g) :
    ¬ (∀ g, lawfullyPossessed g → mayOffer g) := fun h => duty goods priorDuty (h goods title)

/-- II-II.86.4, co.. The first-fruits institution designates particular produce for a natural duty to honor the giver of the harvest. -/
theorem first_fruits_particularize_the_acknowledgment_of_a_received_good
    {G : Type}
    (chosenFirstFruit offeredInThanks acknowledgesGift : G → Prop)
    (harvest : G)
    (selection : chosenFirstFruit harvest)
    (institution : ∀ g, chosenFirstFruit g → offeredInThanks g)
    (meaning : ∀ g, offeredInThanks g → acknowledgesGift g) :
    acknowledgesGift harvest := meaning harvest (institution harvest selection)

end Aquinas.OfferingsAndFirstFruits
