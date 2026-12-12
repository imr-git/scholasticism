import Scholasticism.Aquinas.JusticeAndDetraction

namespace Aquinas.JusticeAndTalebearing

/-- II-II.74.1, co.. Although both can employ private speech, Aquinas distinguishes talebearing by its intended rupture of friendship. -/
theorem breaking_a_friendship_has_a_different_formal_end_from_damaging_a_reputation
    {A G : Type}
    (intendedLoss : A → G)
    (talebearing detraction : A)
    (friendship reputation : G)
    (division : intendedLoss talebearing = friendship)
    (goodName : intendedLoss detraction = reputation)
    (goods : friendship ≠ reputation) :
    talebearing ≠ detraction := fun h => goods (division.symm.trans ((congrArg intendedLoss h).trans goodName))

/-- II-II.74.2, co.. Subject to the article’s ranking of goods, an act aiming to destroy a friendship harms the greater good in comparison with an attack on honor. -/
theorem a_higher_estimate_of_friendship_underlies_the_comparison_of_verbal_faults
    {A G : Type}
    (target : A → G)
    (better : G → G → Prop)
    (graver : A → A → Prop)
    (division insult : A)
    (goods : better (target division) (target insult))
    (comparison : ∀ a b, better (target a) (target b) → graver a b) :
    graver division insult := comparison division insult goods

end Aquinas.JusticeAndTalebearing
