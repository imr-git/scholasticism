import Scholasticism.Lombard.ConversionAndPenance

namespace Lombard.ReadersAndInterpreters

/-- IV.13 c.2 and Augustine, De utilitate credendi 1.1. The motive
    belongs to the quoted definition. Two adherents may differ in it;
    Augustine contrasts the person deceived by apparent truth and piety. -/
theorem adherence_to_the_same_new_opinion_can_differ_in_the_motive_required_by_the_definition {P : Type}
    (interested deceived : P) (invents follows falseNew seeksGain underDefinition : P → Prop)
    (criterion : ∀ p, underDefinition p ↔ falseNew p ∧ seeksGain p ∧ (invents p ∨ follows p))
    (opinion : falseNew interested) (motive : seeksGain interested) (adheres : follows interested)
    (notAuthor : ¬ invents interested) (assent : follows deceived ∧ falseNew deceived)
    (noGain : ¬ seeksGain deceived) :
    underDefinition interested ∧ ¬ underDefinition deceived ∧
      ¬ (∀ p, follows p ∧ falseNew p → underDefinition p) := by
  have classified := (Lombard.following_a_new_false_opinion_for_advantage_satisfies_the_quoted_definition_without_inventing_it
    interested invents follows falseNew seeksGain underDefinition criterion opinion motive adheres notAuthor).1
  have distinction := fun h => noGain ((criterion deceived).mp h).2.1
  exact ⟨classified, distinction, fun all => distinction (all _ assent)⟩

/-- IV.13 c.2 §3 in the Magister Sententiarum text, a marginal note
    in MSS B and D according to Quaracchi 1916, p. 818, apparatus i.
    Fabricating an exposition for applause and differing in sense while
    building up charity meet different conditions in the Gregorian gloss. -/
theorem different_expositions_are_distinguished_by_fabrication_and_charitable_edification {R : Type}
    (flatterer other : R) (fabricates seeksFavor differentSense buildsCharity speaksDivine : R → Prop)
    (invention : fabricates flatterer ∧ seeksFavor flatterer)
    (charity : differentSense other ∧ buildsCharity other)
    (firstClause : ∀ r, fabricates r → seeksFavor r → ¬ speaksDivine r)
    (secondClause : ∀ r, differentSense r → buildsCharity r → speaksDivine r) :
    ¬ speaksDivine flatterer ∧ speaksDivine other ∧
      ¬ (∀ r, differentSense r → ¬ speaksDivine r) := by
  have honest := secondClause _ charity.1 charity.2
  exact ⟨firstClause _ invention.1 invention.2, honest, fun uniform => uniform _ charity.1 honest⟩

end Lombard.ReadersAndInterpreters
