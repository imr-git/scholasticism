import Scholasticism.Aquinas.MoralNewLaw

namespace Aquinas.MoralLawFulfillment

/-- I-II.107.1. Both laws order human beings to God while preparatory and perfected forms of instruction can differ. -/
theorem one_end_is_compatible_with_different_modes_of_formation
    {L G M : Type}
    (endOf : L → G)
    (mode : L → M)
    (oldLaw newLaw : L)
    (unity : endOf oldLaw = endOf newLaw)
    (pedagogy : mode oldLaw ≠ mode newLaw) :
    endOf oldLaw = endOf newLaw ∧ oldLaw ≠ newLaw := ⟨unity, fun h => pedagogy (congrArg mode h)⟩

/-- I-II.107.2. Abstention from needless oaths removes one occasion for violating the prohibition against perjury. -/
theorem a_protective_counsel_can_fulfill_an_earlier_precept
    {A : Type}
    (avoidsNeedlessOath avoidsOccasion safeguardsPrecept : A → Prop)
    (a : A)
    (practice : avoidsNeedlessOath a)
    (occasion : ∀ x, avoidsNeedlessOath x → avoidsOccasion x)
    (protection : ∀ x, avoidsOccasion x → safeguardsPrecept x) :
    safeguardsPrecept a := protection a (occasion a practice)

/-- I-II.107.3. A preparatory order can contain the later fulfillment in potency before the fulfillment is present in act. -/
theorem virtual_containment_differs_from_actual_presence
    {S : Type}
    (prepares containsVirtually alreadyPresent : S → Prop)
    (oldState : S)
    (seed : prepares oldState)
    (potentiality : ∀ x, prepares x → containsVirtually x)
    (unfinished : ¬ alreadyPresent oldState) :
    containsVirtually oldState ∧ ¬ alreadyPresent oldState := ⟨potentiality oldState seed, unfinished⟩

/-- I-II.107.4. Fewer outward observances can coexist with a more demanding requirement about interior affection for the person lacking virtue. -/
theorem outward_burden_and_inward_difficulty_are_distinct
    {L : Type}
    (lighterOutward harderInward : L → L → Prop)
    (oldLaw newLaw : L)
    (ceremonies : lighterOutward newLaw oldLaw)
    (intention : harderInward newLaw oldLaw)
    (contrary : ∀ x y, harderInward x y → ¬ harderInward y x) :
    ¬ (∀ x y, lighterOutward x y → harderInward y x) := fun h => contrary newLaw oldLaw intention (h newLaw oldLaw ceremonies)

end Aquinas.MoralLawFulfillment
