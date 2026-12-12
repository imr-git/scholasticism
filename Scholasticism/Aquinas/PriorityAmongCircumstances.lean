import Scholasticism.Aquinas.TheSevenAndEightCircumstances
import Scholasticism.Aquinas.CircumstancesInTheologicalJudgment

namespace Aquinas.PriorityAmongCircumstances

open Aquinas.MoralCircumstances Aquinas.TheSevenAndEightCircumstances

/-- I–II.7.4 arg. 1, s.c. and ad 1. Aquinas reads the phrase about
    what the action is concerned with as what was done. The measures of
    the action answer neither of the two privileged questions. -/
theorem the_question_what_was_done_is_distinct_from_both_measures_of_the_act :
    heading .result = .what ∧ heading .whereAt ≠ .what ∧ heading .whenAt ≠ .what ∧
    bearing .result = .effect := by
  have title := ((every_rhetorical_heading_has_a_representative_and_only_the_patient_adds_a_case.2.2) .result).2 (Or.inr rfl)
  exact ⟨title, by decide, by decide, ((effect_or_action .result).1).2 rfl⟩

/-- I–II.7.4 arg. 2, co. and ad 2. Exteriority to the substance of an outward performance does not remove the end’s causal priority for a voluntary agent. -/
theorem an_end_outside_the_constituents_of_the_deed_can_still_specify_its_moral_character {Condition Good : Type}
    (why : Condition)
    (endGood : Good)
    (bearsOn : Condition → Good → Prop)
    (movesWill : Good → Prop)
    (specifies constituent : Condition → Prop)
    (finality : bearsOn why endGood)
    (motive : movesWill endGood)
    (humanAct : ∀ c g, bearsOn c g → movesWill g → specifies c)
    (external : ¬ constituent why) :
    specifies why ∧ ¬ constituent why ∧ ¬ (∀ c, specifies c → constituent c) := by
  have h := Aquinas.MoralCircumstances.priority_of_the_final_circumstance bearsOn movesWill specifies why endGood finality motive humanAct
  exact ⟨h, external, fun all => external (all why h)⟩

/-- I–II.7.4 s.c. and co. The end comes first, what was done comes next, and relative bearing can differentiate two further circumstances without making either principal. -/
theorem the_order_of_the_remaining_circumstances_is_relative_to_the_two_principal_considerations {Condition : Type}
    (why what nearer farther : Condition)
    (prior closer : Condition → Condition → Prop)
    (firstRank : prior why what)
    (secondRank : prior what nearer)
    (compared : closer nearer farther)
    (relevance : ∀ c d, closer c d → prior c d)
    (orderTrans : ∀ a b c, prior a b → prior b c → prior a c)
    (orderIrrefl : ∀ c, ¬ prior c c) :
    prior why farther ∧ prior what farther ∧ prior nearer farther ∧ why ≠ farther := by
  have rest := relevance nearer farther compared
  have second := orderTrans what nearer farther secondRank rest
  have first := orderTrans why what farther firstRank second
  exact ⟨first, second, rest, fun same => orderIrrefl farther (same ▸ first)⟩

/-- I–II.7.4 arg. 3 and ad 3. Having the same agent and manner need not determine moral specification when the ends differ. -/
theorem one_agent_and_one_manner_can_accompany_different_intended_ends {Act Good Mode Person Species : Type}
    (x y : Act)
    (agent : Act → Person)
    (manner : Act → Mode)
    (object endOf : Act → Good)
    (material formal : Good → Species)
    (samePerson : agent x = agent y)
    (sameManner : manner x = manner y)
    (sameObject : object x = object y)
    (differentEnds : formal (endOf x) ≠ formal (endOf y)) :
    material (object x) = material (object y) ∧ ¬ (∀ a b, agent a = agent b → manner a = manner b → formal (endOf a) = formal (endOf b)) := by
  obtain ⟨outward, distinct⟩ := Aquinas.MoralGoodness.inner_and_outer_specification object endOf material formal x y sameObject differentEnds
  exact ⟨outward, fun all => distinct (all x y samePerson sameManner)⟩

end Aquinas.PriorityAmongCircumstances
