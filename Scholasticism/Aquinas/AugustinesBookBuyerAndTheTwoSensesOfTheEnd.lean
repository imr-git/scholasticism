import Scholasticism.Aquinas.AttainmentOfTheEnd

namespace Aquinas.AugustinesBookBuyerAndTheTwoSensesOfTheEnd

/-- I–II.1.7 s.c. Augustine, Trinity XIII.3.6. A seller offers a codex for less than its value. A willing buyer who freely pays the higher just price is a counterexample to a universal maxim of choice. -/
theorem the_buyers_election_of_a_just_price_breaks_the_commercial_maxim_while_leaving_the_desire_for_happiness_intact
    {Person : Type} (buyer : Person) (ask pay : Person → Nat) (seeksHappiness : Person → Prop)
    (justPrice : Nat) (lowOffer : ask buyer < justPrice) (voluntaryPayment : pay buyer = justPrice)
    (commonDesire : ∀ p, seeksHappiness p) :
    (∃ p, seeksHappiness p ∧ ask p < pay p) ∧ ¬ (∀ p, pay p ≤ ask p) := by
  have higher : ask buyer < pay buyer := voluntaryPayment.symm ▸ lowOffer
  exact ⟨⟨buyer, commonDesire buyer, higher⟩, fun maxim => (Nat.not_le_of_lt higher) (maxim buyer)⟩

/-- I–II.1.8 s.c. Augustine's Eighty-three Questions 5 supplies scientia as the middle term. The exclusion of beatitude concerns a kind of knowledge and permits sensory perception. -/
theorem the_animals_sensation_survives_the_exclusion_of_beatitude_through_the_missing_middle_term_of_knowledge
    {Being : Type} (animal : Being) (rational scientific sentient blessed : Being → Prop)
    (sense : sentient animal) (noReason : ¬ rational animal)
    (knowledge : ∀ x, scientific x → rational x) (beatitude : ∀ x, blessed x → scientific x) :
    sentient animal ∧ ¬ scientific animal ∧ ¬ blessed animal ∧ ¬ (∀ x, sentient x → blessed x) := by
  have lacks : ¬ scientific animal := fun k => noReason (knowledge animal k)
  have excluded : ¬ blessed animal := fun h => lacks (beatitude animal h)
  exact ⟨sense, lacks, excluded, fun all => excluded (all animal sense)⟩

/-- I–II.1.8 ad argumenta. The Leonine closing clause identifies beatitude with the intellectual attainment of the end. A common divine object therefore permits a blessed rational subject and a subject which shares the object but lacks that attainment. -/
theorem calling_beatitude_the_attainment_of_the_end_excludes_inference_from_the_shared_object_in_the_printed_reply
    {Being Good : Type} (god : Good) (endOf : Being → Good) (rational knowsAndLoves blessed : Being → Prop)
    (person animal : Being) (creation : ∀ x, endOf x = god) (mode : ∀ x, knowsAndLoves x → rational x)
    (receives : knowsAndLoves person) (nonrational : ¬ rational animal)
    (closingGloss : ∀ x, blessed x ↔ knowsAndLoves x) :
    blessed person ∧ ∃ x, endOf x = endOf person ∧ ¬ blessed x := by
  obtain ⟨enjoyment, x, same, excluded⟩ := Aquinas.AttainmentOfTheEnd.sharing_the_object_of_finality_does_not_confer_rational_fruition
    god endOf rational knowsAndLoves creation mode person animal receives nonrational
  exact ⟨(closingGloss person).2 enjoyment, x, same, fun h => excluded ((closingGloss x).1 h)⟩

end Aquinas.AugustinesBookBuyerAndTheTwoSensesOfTheEnd
