import Scholasticism.Lombard.PredicationArguments
import Scholasticism.Aquinas.DivinePredicationAndTheVocabularyOfPerson

namespace Aquinas.Prima

/-- ST I. 29.3, ad 3 Two readings of Jerome’s question to Damasus. -/
theorem the_two_textual_tests_explain_why_the_permission_for_hypostasis_depends_on_its_personal_or_essential_sense
    (Use Word Sense : Type)
    (greekPerson latinPerson greekEssence : Use)
    (word : Use → Word)
    (meaning : Use → Sense)
    (usesGreek permitted : Use → Prop)
    (vocabulary : word greekPerson ≠ word latinPerson)
    (commonMeaning : meaning greekPerson = meaning latinPerson)
    (oneWord : word greekPerson = word greekEssence)
    (twoMeanings : meaning greekPerson ≠ meaning greekEssence)
    (profession : usesGreek greekPerson)
    (approval : permitted greekPerson)
    (confusion : usesGreek greekEssence ∧ ¬ permitted greekEssence)
    : (¬ (∀ x y, meaning x = meaning y → word x = word y) ∧ ¬ (∀ x y, word x = word y → meaning x = meaning y)) ∧ (¬ (∀ x, usesGreek x → ¬ permitted x) ∧ ¬ (∀ x, usesGreek x → permitted x)) := by
  have texts := Lombard.the_same_word_with_different_meanings_and_different_words_with_the_same_meaning_are_independent_tests_in_the_dispute_with_jerome greekPerson latinPerson greekEssence word meaning vocabulary commonMeaning oneWord twoMeanings
  have judgments := jeromes_acceptance_of_three_subsisting_persons_and_rejection_of_three_essences_distinguish_two_uses Use greekPerson greekEssence usesGreek permitted profession approval confusion
  exact ⟨⟨texts.1,texts.2.1⟩,judgments⟩

end Aquinas.Prima
