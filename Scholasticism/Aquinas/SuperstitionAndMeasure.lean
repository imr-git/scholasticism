import Scholasticism.Aquinas.PraiseAndSong

namespace Aquinas.SuperstitionAndMeasure

/-- II-II.92.1, co.. Aquinas’s application of the moral mean allows an error in recipient or manner even where quantity is unchanged. -/
theorem excess_of_worship_can_lie_in_its_addressee_without_excess_in_amount
    {A : Type}
    (addressesUndueRecipient exceedsDueCircumstance excessiveAmount : A → Prop)
    (act : A)
    (recipient : addressesUndueRecipient act)
    (measure : ∀ a, addressesUndueRecipient a → exceedsDueCircumstance a)
    (ordinaryAmount : ¬ excessiveAmount act) :
    ¬ (∀ a, exceedsDueCircumstance a → excessiveAmount a) := fun h => ordinaryAmount (h act (measure act recipient))

/-- II-II.92.2, co.. The first division of superstition separates an error of manner toward God from asking a creature to receive divine worship. -/
theorem an_undue_manner_and_an_undue_recipient_differ_in_formal_object
    {A P : Type}
    (addressee : A → P)
    (undueManner creatureWorship : A)
    (god creature : P)
    (first : addressee undueManner = god)
    (second : addressee creatureWorship = creature)
    (distinction : god ≠ creature) :
    undueManner ≠ creatureWorship := fun h => distinction (first.symm.trans ((congrArg addressee h).trans second))

end Aquinas.SuperstitionAndMeasure
