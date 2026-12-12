import Scholasticism.Aquinas.SacredThingsAndReverence

namespace Aquinas.SpiritualGoodsAndSale

/-- II-II.100.1, co.. Aquinas’s first objection to selling a spiritual good concerns the impossibility of an equivalent earthly price. -/
theorem a_spiritual_gift_outside_earthly_pricing_is_not_proper_matter_for_sale
    {G P : Type}
    (saleable : G → Prop)
    (equivalentPrice : G → P → Prop)
    (gift : G)
    (priceRequired : ∀ g, saleable g → ∃ p, equivalentPrice g p)
    (incommensurable : ∀ p, ¬ equivalentPrice gift p) :
    ¬ saleable gift := fun h => (priceRequired gift h).elim (fun p price => incommensurable p price)

inductive GroundOfPayment where
  | priceOfGrace | ministersSupport
  deriving DecidableEq

structure Transfer where
  amount : Nat
  ground : GroundOfPayment

def treatsGraceAsSale (t : Transfer) : Prop := t.ground = .priceOfGrace

/-- II-II.100.2, co. A payment for grace and a contribution to ministerial maintenance differ by their ground even at the same amount. -/
theorem equal_payments_can_differ_as_price_and_maintenance (amount : Nat) :
    ∃ a b : Transfer, a.amount = amount ∧ b.amount = amount ∧
      treatsGraceAsSale a ∧ ¬ treatsGraceAsSale b :=
  ⟨⟨amount, .priceOfGrace⟩, ⟨amount, .ministersSupport⟩, rfl, rfl, rfl,
    by simp [treatsGraceAsSale]⟩

/-- II-II.100.3, co.. The author’s proviso about withholding a service tests whether payment functions as a condition for its delivery. -/
theorem withholding_a_spiritual_service_until_payment_changes_the_transaction
    {A : Type}
    (withheldUntilPaid conditionalExchange freeMinistration : A → Prop)
    (service : A)
    (condition : withheldUntilPaid service)
    (exchange : ∀ a, withheldUntilPaid a → conditionalExchange a)
    (free : ∀ a, freeMinistration a → ¬ conditionalExchange a) :
    ¬ freeMinistration service := fun h => free service h (exchange service condition)

/-- II-II.100.4, co.. Aquinas distinguishes temporal benefits that require possession of an ecclesiastical office from goods antecedently ordered to a spiritual use. -/
theorem sale_of_an_inseparable_benefit_would_subject_spiritual_office_to_sale
    {G : Type}
    (inseparableFromOffice sold subjectsOfficeToSale lawfullySold : G → Prop)
    (benefice : G)
    (dependence : inseparableFromOffice benefice)
    (entailment : ∀ g, inseparableFromOffice g → sold g → subjectsOfficeToSale g)
    (actual : ∀ g, lawfullySold g → sold g)
    (spiritual : ∀ g, lawfullySold g → ¬ subjectsOfficeToSale g) :
    ¬ lawfullySold benefice := fun h => spiritual benefice h (entailment benefice dependence (actual benefice h))

/-- II-II.100.5, co.. The criterion extends to temporal benefit rendered through service or influence when it is exchanged as consideration. -/
theorem a_temporal_service_can_function_as_the_price_of_a_spiritual_good
    {A : Type}
    (tradedForTemporalService tradedForConsideration simoniacal : A → Prop)
    (grant : A)
    (bargain : tradedForTemporalService grant)
    (valuation : ∀ a, tradedForTemporalService a → tradedForConsideration a)
    (spiritualSale : ∀ a, tradedForConsideration a → simoniacal a) :
    simoniacal grant := spiritualSale grant (valuation grant bargain)

/-- II-II.100.6, co.. Aquinas applies this principle of stewardship to the requirement that spiritual goods be freely dispensed. -/
theorem a_steward_cannot_confer_a_title_contrary_to_the_owners_instructions
    {G : Type}
    (acquiredForPrice respectsOwnersMandate mayRetain : G → Prop)
    (appointment : G)
    (purchased : acquiredForPrice appointment)
    (freeGift : ∀ g, acquiredForPrice g → ¬ respectsOwnersMandate g)
    (title : ∀ g, mayRetain g → respectsOwnersMandate g) :
    ¬ mayRetain appointment := fun h => freeGift appointment purchased (title appointment h)

end Aquinas.SpiritualGoodsAndSale
