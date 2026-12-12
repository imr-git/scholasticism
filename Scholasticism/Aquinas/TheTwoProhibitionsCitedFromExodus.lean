import Scholasticism.Aquinas.FameAndPower

namespace Aquinas.TheTwoProhibitionsCitedFromExodus

/-- I–II.2.4 arg. 1. Aquinas's objection applies diis to rulers. Acts 23:5 quotes the other clause of Exodus. A reading common to both interpretations in the quoted clause cannot by itself settle the difference in the first. -/
theorem agreement_on_the_ruler_in_the_second_clause_does_not_identify_the_referent_of_the_first_clause
    {Subject : Type} (god ruler : Subject) (distinct : god ≠ ruler) :
    ∃ godReading judgesReading : Bool → Subject,
      godReading false = ruler ∧ judgesReading false = ruler ∧
      godReading true = god ∧ judgesReading true = ruler ∧
      ¬ (∀ clause, godReading clause = judgesReading clause) := by
  refine ⟨fun first => if first then god else ruler, fun _ => ruler, rfl, rfl, rfl, rfl, ?_⟩
  intro equal
  exact distinct (equal true)

end Aquinas.TheTwoProhibitionsCitedFromExodus
