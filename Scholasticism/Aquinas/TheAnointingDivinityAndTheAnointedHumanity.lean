import Scholasticism.Aquinas.ConcretePredication
import Scholasticism.Lombard.HypostasisAndNatureArguments

namespace Aquinas.TheAnointingDivinityAndTheAnointedHumanity

/-- III.16.5 arg. 1 and ad 1. Lombard's test of a transfer from
the begotten subject to the common essence applies before the analogous
claim about what the Son suffered. -/
theorem the_personal_predicate_of_generation_is_a_counterexample_to_an_unrestricted_transfer_to_nature
    {P N : Type} (father son : P) (nature : P → N) (begotten : P → Prop) (generates : N → N → Prop)
    (personal : begotten son) (one : nature father = nature son) (noSelf : ∀ n, ¬ generates n n) :
    begotten son ∧ ¬ (∀ p, begotten p → generates (nature father) (nature p)) := by
  have test := Lombard.the_common_essence_is_not_begotten_even_though_its_possessor_is_begotten
    father son nature begotten generates personal one noSelf
  exact ⟨test.1, fun distribute => test.2 (distribute son test.1)⟩

/-- III.16.5 s.c., co. The suffering of the one Son can have a
determinate human ground which excludes divinity as a passible nature. -/
theorem the_person_who_suffers_has_a_ground_for_passion_without_making_deity_passible
    {P N : Type} (son : P) (human divine : N) (passible : N → Prop) (ground : P → N → Prop)
    (suffering : ground son human) (proper : ∀ n, passible n → n = human)
    (distinct : divine ≠ human) :
    (∃ n, ground son n) ∧ ¬ passible divine ∧ ¬ (∀ n, ground son human → passible n) := by
  have result := Aquinas.ConcretePredication.an_exclusive_property_does_not_pass_between_abstract_natures
    son human divine passible ground suffering proper distinct
  exact ⟨result.1, result.2, fun all => result.2 (all divine suffering)⟩

/-- III.16.5 arg. 2 and ad 2. To call the Word's nature incarnate
can indicate union with flesh. Equating incarnation with a conversion
into flesh would collapse the two natures in the very case proposed. -/
theorem calling_the_nature_incarnate_because_of_union_does_not_require_its_conversion_into_flesh
    {P N : Type} (word : P) (divine human : N) (united : P → N → N → Prop)
    (assumed : united word divine human) (different : divine ≠ human) :
    (∃ p, united p divine human) ∧ ¬ (∀ p x y, united p x y → x = y) := by
  have relation := Lombard.union_of_natures_in_one_person_does_not_require_conversion_of_either_nature
    divine human word united assumed different
  exact ⟨⟨word, relation.1⟩, relation.2⟩

/-- III.16.5 arg. 3 and ad 3. Allow a participated saving power and
deny that being uncreated can be received. The existence of the former
does not license transfer of all divine properties or reverse reception. -/
theorem a_participated_saving_power_does_not_confer_the_uncreated_mode_or_reverse_the_direction_of_reception
    {N A : Type} (human divine : N) (saves uncreated : A) (receivedFrom : N → N → A → Prop)
    (communicable : A → Prop) (gift : receivedFrom human divine saves)
    (limit : ∀ n m a, receivedFrom n m a → communicable a) (proper : ¬ communicable uncreated)
    (noAcquisition : ∀ a, ¬ receivedFrom divine human a) :
    (communicable saves ∧ ¬ receivedFrom human divine uncreated) ∧
    ¬ (∀ n m a, receivedFrom n m a → receivedFrom m n a) ∧ saves ≠ uncreated := by
  have shared := limit human divine saves gift
  exact ⟨⟨shared, fun h => proper (limit human divine uncreated h)⟩,
    fun reverse => noAcquisition saves (reverse human divine saves gift), fun h => proper (h ▸ shared)⟩

/-- III.16.5 co. Leo allows concrete designation from either nature.
The meaning of a name and the person denoted by it are distinct data. -/
inductive Designation where | christ | sonOfGod | jesus deriving DecidableEq
inductive NatureSignified where | both | divine | human deriving DecidableEq
def signifies : Designation → NatureSignified
  | .christ => .both | .sonOfGod => .divine | .jesus => .human

theorem the_three_concrete_designations_can_differ_in_meaning_while_denoting_one_whole_person
    {P : Type} (son : P) (n m : Designation) :
    let denotes := fun _ : Designation => son
    denotes n = denotes m ∧ signifies .christ ≠ signifies .sonOfGod ∧
      signifies .sonOfGod ≠ signifies .jesus := by
  exact ⟨rfl, by decide, by decide⟩

end Aquinas.TheAnointingDivinityAndTheAnointedHumanity
