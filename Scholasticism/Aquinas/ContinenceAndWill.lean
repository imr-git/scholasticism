import Scholasticism.Aquinas.KindsAndObjectsOfSexualWrong

namespace Aquinas.ContinenceAndWill

/-- II-II.155.1, co.. In the Aristotelian sense, continence governs the will under strong contrary desire and so lacks the full integration of temperance. -/
theorem self_command_can_be_praiseworthy_while_unruly_desire_remains
    {A : Type}
    (resistsUnrulyDesire praiseworthy fullyOrderedAppetite : A → Prop)
    (struggle : A)
    (resistance : resistsUnrulyDesire struggle)
    (good : ∀ a, resistsUnrulyDesire a → praiseworthy a)
    (conflict : ¬ fullyOrderedAppetite struggle) :
    ∃ a, praiseworthy a ∧ ¬ fullyOrderedAppetite a := ⟨struggle, good struggle resistance, conflict⟩

/-- II-II.155.2, co.. Aquinas distinguishes restraint of attraction from firmness against a passion causing withdrawal. -/
theorem restraint_properly_concerns_a_passion_moving_toward_an_object
    {A : Type}
    (repelsFromGood drawsTowardPleasure continenceInStrictMatter : A → Prop)
    (fear : A)
    (withdrawal : repelsFromGood fear)
    (distinction : ¬ drawsTowardPleasure fear)
    (proper : ∀ a, continenceInStrictMatter a → drawsTowardPleasure a) :
    ∃ a, repelsFromGood a ∧ ¬ continenceInStrictMatter a := ⟨fear, withdrawal, fun h => distinction (proper fear h)⟩

structure Deliberation where
  seesReasonToResist : Bool
  contraryAppetite : Bool
  choosesResistance : Bool

/-- II-II.155.3, co. Two cases agree in recognizing a reason to resist and experiencing contrary desire, while the will chooses differently. -/
theorem reason_and_appetite_can_agree_between_cases_while_choice_differs :
    ∃ a b : Deliberation, a.seesReasonToResist = true ∧ b.seesReasonToResist = true ∧
      a.contraryAppetite = true ∧ b.contraryAppetite = true ∧
      a.choosesResistance ≠ b.choosesResistance :=
  ⟨⟨true, true, true⟩, ⟨true, true, false⟩, rfl, rfl, rfl, rfl, by decide⟩

/-- II-II.155.4, co.. Aquinas compares resisting disorder with a settled habit in which sense appetite itself follows reason. -/
theorem temperance_adds_an_ordering_of_appetite_to_the_good_choice
    {A : Type}
    (choosesRight orderedAppetite fullyTemperate : A → Prop)
    (resistance : A)
    (choice : choosesRight resistance)
    (struggle : ¬ orderedAppetite resistance)
    (fullness : ∀ a, fullyTemperate a → orderedAppetite a) :
    ∃ a, choosesRight a ∧ ¬ fullyTemperate a := ⟨resistance, choice, fun h => struggle (fullness resistance h)⟩

end Aquinas.ContinenceAndWill
