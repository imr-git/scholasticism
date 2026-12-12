import Scholasticism.Aquinas.JusticeAndCursing

namespace Aquinas.JusticeInExchange

/-- II-II.77.1, co.. Aquinas allows the seller’s own loss to enter the valuation but separates it from the extra benefit arising purely from the buyer’s situation. -/
theorem the_buyers_special_advantage_is_distinct_from_a_loss_suffered_by_the_seller
    {G : Type}
    (buyerBenefit sellerLoss chargeableOnLoss : G → Prop)
    (extra : G)
    (circumstances : buyerBenefit extra)
    (sellerUnharmed : ¬ sellerLoss extra)
    (compensation : ∀ g, chargeableOnLoss g → sellerLoss g) :
    buyerBenefit extra ∧ ¬ chargeableOnLoss extra := ⟨circumstances, fun h => sellerUnharmed (compensation extra h)⟩

/-- II-II.77.2, co.. Aquinas separates the seller’s original ignorance of a defect from the later knowledge of a loss calling for repair. -/
theorem an_unknown_defect_can_become_a_duty_of_compensation_when_discovered
    {S : Type}
    (knowsDefect buyerLost owesRepair : S → Prop)
    (before after : S)
    (innocentError : ¬ knowsDefect before)
    (discovery : knowsDefect after)
    (damage : buyerLost after)
    (remedy : ∀ s, knowsDefect s → buyerLost s → owesRepair s) :
    before ≠ after ∧ owesRepair after := ⟨fun h => innocentError (h.symm ▸ discovery), remedy after discovery damage⟩

/-- II-II.77.3, co.. The duty Aquinas assigns to a seller in this case arises from the danger or loss created by offering a defective good to someone unaware of the defect. -/
theorem an_undisclosed_dangerous_defect_can_deprive_the_buyer_of_a_safe_choice
    {G : Type}
    (dangerous buyerUnaware disclosureDue : G → Prop)
    (article : G)
    (defect : dangerous article)
    (hiddenFromBuyer : buyerUnaware article)
    (safeguard : ∀ g, dangerous g → buyerUnaware g → disclosureDue g) :
    disclosureDue article := safeguard article defect hiddenFromBuyer

/-- II-II.77.4, co.. Profit can recompense the work of bringing a needed good to a community without becoming the trader’s ultimate end. -/
theorem a_traders_gain_can_be_ordered_to_support_or_public_service
    {A : Type}
    (seeksProfit servesCommunity treatsProfitAsUltimate : A → Prop)
    (trade : A)
    (earnings : seeksProfit trade)
    (supply : servesCommunity trade)
    (subordination : ¬ treatsProfitAsUltimate trade) :
    ∃ a, seeksProfit a ∧ servesCommunity a ∧ ¬ treatsProfitAsUltimate a := ⟨trade, earnings, supply, subordination⟩

end Aquinas.JusticeInExchange
