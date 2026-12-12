import Scholasticism.Aquinas.AvariceAndWealth

namespace Aquinas.ProdigalityAndMeasure

/-- II-II.119.1, co. For a fixed stock, giving more than the benchmark leaves less to retain, a numerical illustration of the opposite directions described in the article. -/
theorem a_fixed_stock_links_excess_outflow_and_deficient_retention
    (stock properGiving actualGiving : Nat) (withinStock : actualGiving ≤ stock)
    (excess : properGiving < actualGiving) : stock - actualGiving < stock - properGiving := by omega

/-- II-II.119.2, co.. The article argues that prodigality corrupts the measure governing a liberal act. -/
theorem failure_of_the_mean_in_giving_is_a_defect_even_on_the_side_of_excess
    {A : Type}
    (givesBeyondMeasure respectsMean virtuousGiving : A → Prop)
    (excess : A)
    (outflow : givesBeyondMeasure excess)
    (defect : ∀ a, givesBeyondMeasure a → ¬ respectsMean a)
    (virtue : ∀ a, virtuousGiving a → respectsMean a) :
    ¬ virtuousGiving excess := fun h => defect excess outflow (virtue excess h)

/-- II-II.119.3, co.. Aquinas appeals to the actual benefit of outlays in his comparison of prodigality and avarice taken in themselves. -/
theorem giving_beyond_measure_can_still_help_a_recipient
    {A : Type}
    (givesBeyondMeasure relievesNeed benefitsAnother : A → Prop)
    (gift : A)
    (excess : givesBeyondMeasure gift)
    (recipient : relievesNeed gift)
    (benefit : ∀ a, relievesNeed a → benefitsAnother a) :
    ∃ a, givesBeyondMeasure a ∧ benefitsAnother a := ⟨gift, excess, benefit gift recipient⟩

end Aquinas.ProdigalityAndMeasure
