import Scholasticism.Aquinas.AttainmentOfTheEnd

namespace Aquinas.AugustinesDefinitionOfTheFinalGoodAndAquinasAccountOfDesire

/-- I–II.1.6 s.c. with 1.7 ad 1. Augustine writes about what should be sought. An agent can recognize a good as something to seek and still treat it as sufficient in error. -/
theorem an_order_of_goods_worth_seeking_does_not_by_itself_correct_a_mistaken_identification_of_fulfilment
    {Person Good : Type} (p : Person) (highest : Good) (chosen : Person → Good)
    (takesAsComplete : Person → Good → Prop) (fulfils eligible : Good → Prop)
    (oughtToSeekFor : Good → Good → Prop)
    (definitionOfEnd : ∀ g, eligible g → g ≠ highest → oughtToSeekFor g highest)
    (eligibleGood : eligible (chosen p)) (pursuit : takesAsComplete p (chosen p))
    (real : fulfils highest) (mistake : ¬ fulfils (chosen p)) :
    oughtToSeekFor (chosen p) highest ∧ (∃ g, takesAsComplete p g) ∧
      ¬ (∀ g, takesAsComplete p g → fulfils g) := by
  obtain ⟨aim, difference, error⟩ := Aquinas.AttainmentOfTheEnd.an_erroneous_choice_can_preserve_the_aim_at_fulfilment
    p highest chosen takesAsComplete fulfils pursuit real mistake
  exact ⟨definitionOfEnd _ eligibleGood difference, aim, fun success => error (success _ pursuit)⟩

end Aquinas.AugustinesDefinitionOfTheFinalGoodAndAquinasAccountOfDesire
