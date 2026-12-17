import Scholasticism.Aquinas.ChastityAndSignification

namespace Aquinas.VirginityAndPurpose

/-- II-II.152.1, co.. In treating virginity Aquinas distinguishes an incidental bodily sign, material experience, and an enduring purpose of will. -/
theorem physical_condition_alone_does_not_determine_a_moral_purpose
    {P : Type}
    (bodilyCondition enduringPurpose : P → Prop)
    (person : P)
    (body : bodilyCondition person)
    (noResolution : ¬ enduringPurpose person) :
    ¬ (∀ p, bodilyCondition p → enduringPurpose p) := fun h => noResolution (h person body)

/-- II-II.152.2, co.. Aquinas invokes the hierarchy of goods and 1 Corinthians 7 to interpret freely chosen abstention for contemplation. -/
theorem setting_aside_a_lesser_good_can_be_ordered_to_the_good_of_contemplation
    {A : Type}
    (forDivineContemplation orderedToHigherGood praiseworthy : A → Prop)
    (dedication : A)
    (purpose : forDivineContemplation dedication)
    (ordering : ∀ a, forDivineContemplation a → orderedToHigherGood a)
    (evaluation : ∀ a, orderedToHigherGood a → praiseworthy a) :
    praiseworthy dedication := evaluation dedication (ordering dedication purpose)

/-- II-II.152.3, co.. Aquinas defines the particular perfection under discussion through a continuing purpose for divine service. -/
theorem a_special_purpose_can_distinguish_a_dedication_within_chastity
    {A : Type}
    (chaste hasPerpetualPurpose specialDedication : A → Prop)
    (maritalAct : A)
    (ordered : chaste maritalAct)
    (distinctPurpose : ¬ hasPerpetualPurpose maritalAct)
    (form : ∀ a, specialDedication a → hasPerpetualPurpose a) :
    ∃ a, chaste a ∧ ¬ specialDedication a := ⟨maritalAct, ordered, fun h => distinctPurpose (form maritalAct h)⟩

/-- II-II.152.4, co.. Aquinas argues for virginity’s comparative rank through the primacy he assigns its contemplative end. -/
theorem the_comparison_of_states_depends_on_the_assigned_order_of_ends
    {S E : Type}
    (characteristicEnd : S → E)
    (preferredEnd : E → E → Prop)
    (higherOnThisGround : S → S → Prop)
    (consecrated married : S)
    (hierarchy : preferredEnd (characteristicEnd consecrated) (characteristicEnd married))
    (rule : ∀ s t, preferredEnd (characteristicEnd s) (characteristicEnd t) → higherOnThisGround s t) :
    higherOnThisGround consecrated married := rule consecrated married hierarchy

/-- II-II.152.5, co.. Aquinas contrasts virginity’s rank within chastity with the higher rank assigned to direct union with God. -/
theorem preeminence_in_a_genus_does_not_entail_preeminence_among_all_virtues
    {V : Type}
    (firstInClass firstAbsolutely : V → Prop)
    (virginity : V)
    (classRank : firstInClass virginity)
    (higherVirtues : ¬ firstAbsolutely virginity) :
    ¬ (∀ v, firstInClass v → firstAbsolutely v) := fun h => higherVirtues (h virginity classRank)

end Aquinas.VirginityAndPurpose
