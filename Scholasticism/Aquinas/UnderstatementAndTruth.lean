import Scholasticism.Aquinas.BoastingAndExcess

namespace Aquinas.UnderstatementAndTruth

/-- II-II.113.1, co.. The result on modest disclosure applies to Aquinas’s distinction between silence and false denial in speaking of oneself. -/
theorem truthful_reticence_is_compatible_with_undisclosed_excellence
    {G : Type}
    (possessed disclosed : G → Prop)
    (lesser greater : G)
    (minorGood : possessed lesser ∧ disclosed lesser)
    (majorGood : possessed greater ∧ ¬ disclosed greater)
    (truthful : ∀ g, disclosed g → possessed g) :
    (∀ g, disclosed g → possessed g) ∧ (∃ g, disclosed g) ∧ (∃ g, possessed g ∧ ¬ disclosed g) := Aquinas.TruthAndManifestation.modest_disclosure_can_be_true_without_disclosing_every_excellence possessed disclosed lesser greater minorGood majorGood truthful

/-- II-II.113.2, co.. Understatement used to manipulate can carry a graver end than an ordinary boast, qualifying the usual ranking. -/
theorem a_deceptive_motive_can_reverse_the_ordinary_comparison_with_boasting
    {A : Type}
    (understates boasts : A → Prop)
    (graver : A → A → Prop)
    (deception vanity : A)
    (irony : understates deception)
    (boast : boasts vanity)
    (motive : graver deception vanity)
    (asymmetric : ∀ a c, graver a c → ¬ graver c a) :
    ¬ (∀ a c, understates a → boasts c → graver c a) := fun h => asymmetric deception vanity motive (h deception vanity irony boast)

end Aquinas.UnderstatementAndTruth
