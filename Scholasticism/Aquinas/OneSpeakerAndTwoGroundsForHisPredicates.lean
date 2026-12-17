import Scholasticism.Aquinas.ConcretePredication
import Scholasticism.Lombard.HypostasisAndNatureArguments

namespace Aquinas.OneSpeakerAndTwoGroundsForHisPredicates

/-- III.16.4 arg. 1, ad 1. Contradiction requires a common respect.
Predicating change in humanity and denying change in divinity supplies
a reason for distinguishing the natures, not for multiplying the person. -/
theorem affirming_and_denying_change_of_the_same_subject_requires_distinct_respects
    {P N : Type} (word : P) (human divine : N) (changes : P → N → Prop)
    (passible : changes word human) (immutable : ¬ changes word divine) :
    human ≠ divine ∧ (∃ n, changes word n) ∧ ¬ (∀ n, changes word n) := by
  exact ⟨fun h => immutable (h ▸ passible), ⟨human, passible⟩, fun all => immutable (all divine)⟩

/-- III.16.4 s.c., co. The properties of the flesh can belong to God
who suffered while the human bearer is truly named under what he had
from eternity. Substituting the concrete name leaves the ground fixed. -/
theorem the_one_called_lord_of_glory_can_suffer_in_the_flesh_without_suffering_in_divinity
    {P N A : Type} (word man : P) (divine human : N) (cross eternal : A)
    (ground : P → N → A → Prop) (same : word = man) (suffers : ground man human cross)
    (glory : ground word divine eternal) (impassible : ¬ ground word divine cross) :
    ground word human cross ∧ ground man divine eternal ∧ ¬ ground man divine cross ∧
    ¬ (∀ n, ground word n cross) := by
  have exchange := Aquinas.ConcretePredication.communication_of_idioms_preserves_the_respect
    word man divine human cross eternal ground same suffers glory
  exact ⟨exchange.1, exchange.2, same ▸ impassible, fun all => impassible (all divine)⟩

/-- III.16.4 arg. 2, ad 2. The Ephesian sermon argues from a choice
made for human salvation. Its account admits humiliation in the assumed
nature without a corresponding injury in the divine nature. -/
theorem a_humiliation_freely_chosen_for_salvation_can_be_real_without_injuring_divinity
    {A : Type} (passion : A) (chosenForSalvation belongsToHumanity injuresDeity : A → Prop)
    (voluntary : chosenForSalvation passion) (humiliation : belongsToHumanity passion)
    (inviolable : ∀ a, chosenForSalvation a → ¬ injuresDeity a) :
    (∃ a, chosenForSalvation a ∧ belongsToHumanity a ∧ ¬ injuresDeity a) ∧
    ¬ (∀ a, belongsToHumanity a → injuresDeity a) := by
  have safe := inviolable passion voluntary
  exact ⟨⟨passion, voluntary, humiliation, safe⟩, fun all => safe (all passion humiliation)⟩

/-- III.16.4 arg. 3, ad 3. Being assumed belongs to the nature as
such. From the one bearer of the assumed nature one cannot infer that
another person was assumed, or transfer assumption to the divine bearer. -/
theorem bearing_the_assumed_humanity_does_not_make_the_assuming_word_an_assumed_person
    {P N : Type} (word : P) (human : N) (borneBy : N → P → Prop)
    (assumedNature : N → Prop) (assumedPerson : P → Prop)
    (assumed : assumedNature human) (bears : borneBy human word)
    (unique : ∀ p, borneBy human p → p = word)
    (otherSubject : ∀ p, assumedPerson p → ∃ q, q ≠ p ∧ borneBy human q) :
    (∃ n, assumedNature n ∧ borneBy n word) ∧ ¬ assumedPerson word := by
  have one := Lombard.concrete_reference_to_the_assumed_humanity_does_not_supply_a_second_person
    human word borneBy assumedNature assumed bears unique
  exact ⟨one.1, fun h => one.2 (otherSubject word h)⟩

/-- III.16.4 co. The Nestorian rule as Aquinas reports it permits the
common name Christ for either sort of predicate. Cyril's rule recognizes
one person under the more specific concrete names as well. -/
inductive Name where | christ | word | man deriving DecidableEq
inductive Ground where | divine | human deriving DecidableEq
def restricted : Name → Ground → Bool
  | .christ, _ | .word, .divine | .man, .human => true
  | _, _ => false

theorem agreement_on_what_is_said_of_christ_does_not_settle_what_may_be_said_of_the_word
    (g : Ground) :
    restricted .christ g = true ∧ restricted .word .human = false ∧
    restricted .man .divine = false ∧
    ¬ (∀ n g, restricted .christ g = true → restricted n g = true) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro all
  have impossible := all .word .human rfl
  contradiction

end Aquinas.OneSpeakerAndTwoGroundsForHisPredicates
