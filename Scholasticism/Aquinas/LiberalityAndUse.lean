import Scholasticism.Aquinas.ContentionAndCompany

namespace Aquinas.LiberalityAndUse

/-- II-II.117.1, co.. Aquinas applies Augustine’s account of virtue to goods whose possession does not by itself settle the quality of their use. -/
theorem external_goods_admit_both_good_and_bad_uses
    {G A : Type}
    (uses : A → G → Prop)
    (goodUse : A → Prop)
    (wealth : G)
    (giving hoarding : A)
    (usesBoth : uses giving wealth ∧ uses hoarding wealth)
    (quality : goodUse giving ∧ ¬ goodUse hoarding) :
    ∃ g a c, uses a g ∧ uses c g ∧ goodUse a ∧ ¬ goodUse c := ⟨wealth, giving, hoarding, usesBoth.1, usesBoth.2, quality⟩

/-- II-II.117.2, co.. Aquinas’s use of money includes owned goods valued as transferable wealth. -/
theorem what_can_be_transferred_to_another_enters_the_matter_of_liberality
    {G : Type}
    (ownedTransferable countsAsWealth matterOfLiberality : G → Prop)
    (good : G)
    (possessed : ownedTransferable good)
    (valuation : ∀ g, ownedTransferable g → countsAsWealth g)
    (subject : ∀ g, countsAsWealth g → matterOfLiberality g) :
    matterOfLiberality good := subject good (valuation good possessed)

/-- II-II.117.3, co.. The article identifies the act suited to wealth by treating it as useful for human ends. -/
theorem the_proper_act_toward_wealth_as_an_instrument_concerns_its_use
    {G : Type}
    (isWealth instrumentalGood orderedToUse : G → Prop)
    (goods : ∀ g, isWealth g → instrumentalGood g)
    (means : ∀ g, instrumentalGood g → orderedToUse g) :
    ∀ g, isWealth g → orderedToUse g := fun g h => means g (goods g h)

/-- II-II.117.4, co.. Among expenditures, giving goes beyond spending on oneself because its benefit reaches another. -/
theorem giving_and_personal_spending_both_put_wealth_to_use
    {A : Type}
    (spends benefitsAnother : A → Prop)
    (gift personalUse : A)
    (outflows : spends gift ∧ spends personalUse)
    (reach : benefitsAnother gift ∧ ¬ benefitsAnother personalUse) :
    (∃ a, spends a ∧ benefitsAnother a) ∧ (∃ a, spends a ∧ ¬ benefitsAnother a) := ⟨⟨gift, outflows.1, reach.1⟩, ⟨personalUse, outflows.2, reach.2⟩⟩

/-- II-II.117.5, co.. Liberality and justice can both transfer exterior goods to another while differing in the ground of title. -/
theorem a_free_gift_of_ones_own_differs_from_returning_the_recipients_due
    {A : Type}
    (fromOwnProperty alreadyOwed strictRepayment : A → Prop)
    (gift : A)
    (own : fromOwnProperty gift)
    (gratuitous : ¬ alreadyOwed gift)
    (debt : ∀ a, strictRepayment a → alreadyOwed a) :
    ∃ a, fromOwnProperty a ∧ ¬ strictRepayment a := ⟨gift, own, fun h => gratuitous (debt gift h)⟩

/-- II-II.117.6, co.. Aquinas distinguishes indirect usefulness from ranking a virtue by its proper object. -/
theorem broad_secondary_usefulness_does_not_alone_determine_a_virtues_rank
    {V : Type}
    (moreWidelyUseful higherByProperGood : V → V → Prop)
    (liberal other : V)
    (usefulness : moreWidelyUseful liberal other)
    (priority : higherByProperGood other liberal)
    (asymmetry : ∀ a c, higherByProperGood a c → ¬ higherByProperGood c a) :
    ¬ (∀ a c, moreWidelyUseful a c → higherByProperGood a c) := fun h => asymmetry other liberal priority (h liberal other usefulness)

end Aquinas.LiberalityAndUse
