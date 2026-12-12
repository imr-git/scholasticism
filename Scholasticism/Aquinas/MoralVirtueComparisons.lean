import Scholasticism.Aquinas.MoralVirtueConnection

namespace Aquinas.MoralVirtueComparisons

/-- I-II.66.1. Two subjects may attain the same rational measure with different promptness. -/
theorem sharing_a_target_allows_unequal_readiness
    {A T R : Type}
    (target : A → T)
    (readiness : A → R)
    (a b : A)
    (endpoint : target a = target b)
    (promptness : readiness a ≠ readiness b) :
    ¬ (∀ x y, target x = target y → readiness x = readiness y) := fun h => promptness (h a b endpoint)

/-- I-II.66.2. One subject’s common rule of judgment is compatible with diverse acquired facility in different materials. -/
theorem common_prudence_does_not_equalize_facility
    {H R D : Type}
    (ruleOf : H → R)
    (inclination : H → D)
    (a b : H)
    (prudence : R)
    (first : ruleOf a = prudence)
    (second : ruleOf b = prudence)
    (facility : inclination a ≠ inclination b) :
    ruleOf a = ruleOf b ∧ inclination a ≠ inclination b := ⟨first.trans second.symm, facility⟩

/-- I-II.66.3. Intellect is superior according to its object and appetite according to moving the other powers to action. -/
theorem dignity_and_motivation_give_different_comparisons
    {H : Type}
    (higherObject movesToUse betterHabit betterForAct : H → H → Prop)
    (intellectual moral : H)
    (objectOrder : higherObject intellectual moral)
    (motivation : movesToUse moral intellectual)
    (objects : ∀ x y, higherObject x y → betterHabit x y)
    (exercise : ∀ x y, movesToUse x y → betterForAct x y) :
    betterHabit intellectual moral ∧ betterForAct moral intellectual := ⟨objects intellectual moral objectOrder, exercise moral intellectual motivation⟩

/-- I-II.66.4. Justice perfects the rational appetite in rendering what is due to another and thereby surpasses virtue concerned with moderating sensitive passion. -/
theorem justice_precedes_temperance_in_the_comparison_of_moral_virtues
    {H : Type}
    (perfectsWill rendersDue governsPassions : H → Prop)
    (outranks : H → H → Prop)
    (justice temperance : H)
    (subjectOfJustice : perfectsWill justice)
    (objectOfJustice : rendersDue justice)
    (subjectOfTemperance : governsPassions temperance)
    (rationalGood : ∀ x y, perfectsWill x → rendersDue x → governsPassions y → outranks x y) :
    outranks justice temperance := rationalGood justice temperance subjectOfJustice objectOfJustice subjectOfTemperance

/-- I-II.66.5. The habit taking the highest cause as its object has a criterion for judging lower causal sciences. -/
theorem wisdom_judges_by_the_highest_cause
    {H C : Type}
    (objectOf : H → C)
    (higher : C → C → Prop)
    (governs : H → H → Prop)
    (wisdom : H)
    (lowerScience : H)
    (cause : higher (objectOf wisdom) (objectOf lowerScience))
    (judgmentOrder : ∀ x y, higher (objectOf x) (objectOf y) → governs x y) :
    governs wisdom lowerScience := judgmentOrder wisdom lowerScience cause

/-- I-II.66.6. Faith and hope retain distance from their common divine object whereas charity unites affectively to it. -/
theorem charity_is_nearer_to_the_object_held_in_common
    {V : Type}
    (unites distant : V → Prop)
    (superior : V → V → Prop)
    (charity faith hope : V)
    (union : unites charity)
    (unseen : distant faith)
    (future : distant hope)
    (proximity : ∀ x y, unites x → distant y → superior x y) :
    superior charity faith ∧ superior charity hope := ⟨proximity charity faith union unseen, proximity charity hope union future⟩

end Aquinas.MoralVirtueComparisons
