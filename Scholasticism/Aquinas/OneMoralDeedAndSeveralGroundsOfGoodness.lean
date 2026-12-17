import Scholasticism.Aquinas.MoralExterior
import Scholasticism.Aquinas.AnalogicalNamingAndThePriorityOfItsTerms

namespace Aquinas.OneMoralDeedAndSeveralGroundsOfGoodness

/-- I–II.20.3 arg. 1, s.c. and ad 1. Choice commands and execution carries out the choice. Distinct operative powers distinguish natural activities. The ordered form and matter may still constitute one moral deed. -/
theorem a_choice_and_its_execution_can_form_one_moral_act_under_different_natural_powers {Activity Deed Power : Type}
    (choice performance : Activity)
    (faculty : Activity → Power)
    (moralAct : Activity → Deed)
    (directs : Activity → Activity → Prop)
    (distinct : faculty choice ≠ faculty performance)
    (command : directs choice performance)
    (unity : ∀ a b, directs a b → moralAct a = moralAct b) :
    (choice ≠ performance ∧ moralAct choice = moralAct performance) ∧ ¬ (∀ a b, moralAct a = moralAct b → faculty a = faculty b) := by
  have same := unity _ _ command
  exact ⟨⟨fun e => distinct (congrArg faculty e),same⟩,fun rule => distinct (rule _ _ same)⟩

/-- I–II.20.3 co. Compare a bitter medicine good solely as restoring health and a medicine also good in taste. Counting the remedies or their ends cannot by itself determine how many distinct reasons for goodness apply. -/
theorem the_bitter_and_the_pleasant_medicines_distinguish_one_ground_from_two {Ground Remedy : Type}
    (bitter pleasant : Remedy)
    (taste cure : Ground)
    (goodUnder : Remedy → Ground → Prop)
    (bitterUseful : goodUnder bitter cure)
    (soleGround : ∀ g, goodUnder bitter g → g = cure)
    (pleasantTaste : goodUnder pleasant taste)
    (pleasantUseful : goodUnder pleasant cure)
    (distinct : taste ≠ cure) :
    (goodUnder bitter cure ∧ ¬ goodUnder bitter taste) ∧ (∃ x y, x ≠ y ∧ goodUnder pleasant x ∧ goodUnder pleasant y) := by
  have two := Aquinas.MoralExterior.independent_goodness_beside_the_end goodUnder taste cure pleasant pleasantTaste pleasantUseful distinct
  exact ⟨⟨bitterUseful,fun h => distinct (soleGround _ h)⟩,two⟩

/-- I–II.20.3 arg. 2 and ad 2. The moral habit is ordered to its act as an end. Prudence directs how to attain it. Aquinas appeals to participation in right reason to account for a common aspect of goodness despite the difference of habits. -/
theorem different_habits_may_share_the_rectitude_of_reason_concerning_a_virtuous_end {Habit Measure Task : Type}
    (prudence virtue : Habit)
    (prudentDirection uprightAppetite : Task)
    (office : Habit → Task)
    (reasonOfGood : Habit → Measure)
    (means : office prudence = prudentDirection)
    (endAct : office virtue = uprightAppetite)
    (different : prudentDirection ≠ uprightAppetite)
    (participates : reasonOfGood virtue = reasonOfGood prudence) :
    (prudence ≠ virtue ∧ reasonOfGood virtue = reasonOfGood prudence) ∧ ¬ (∀ a b, reasonOfGood a = reasonOfGood b → office a = office b) := by
  have d : office prudence ≠ office virtue := fun eq => different (means.symm.trans (eq.trans endAct))
  exact ⟨⟨fun h => d (congrArg office h),participates⟩,fun rule => d (rule _ _ participates.symm)⟩

/-- I–II.20.3 arg. 3 and ad 3, with I.13.5. Medicine causes health and urine signifies it. These relations converge on the animal, whose health supplies the one formal referent of both attributions. This differs from two instances of heat in heater and heated subject. -/
theorem the_health_caused_by_a_remedy_and_signified_by_a_sample_can_be_one {Kind State : Type}
    (medicine urine animal : Kind)
    (causesHealth signifiesHealth ordered : Kind → Kind → Prop)
    (primaryHealth : Kind → State)
    (evidence : causesHealth medicine animal ∧ signifiesHealth urine animal)
    (causalOrder : ∀ x y, causesHealth x y → ordered x y)
    (signOrder : ∀ x y, signifiesHealth x y → ordered x y)
    (reference : ∀ x y, ordered x y → primaryHealth x = primaryHealth y) :
    (∃ k, ordered medicine k ∧ ordered urine k) ∧ primaryHealth medicine = primaryHealth urine := by
  have focal := Aquinas.Prima.a_common_focal_term_and_a_direct_relation_are_two_patterns_of_analogy Kind medicine urine animal causesHealth signifiesHealth ordered evidence causalOrder signOrder
  exact ⟨focal.1,(reference _ _ focal.2).trans (reference _ _ (signOrder _ _ evidence.2)).symm⟩

end Aquinas.OneMoralDeedAndSeveralGroundsOfGoodness
