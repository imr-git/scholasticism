import Scholasticism.Aquinas.MoralCardinalVirtues

namespace Aquinas.TheVirtuesThatLendOneAnotherTheirNames

/-- From the same habit one obtains firmness as a habit, right order to an
end as a virtue, and measure as a moral virtue participating in reason.
Three descriptions do not require three distinct bearers. -/
theorem the_three_general_conditions_follow_in_one_bearer_from_three_aspects_of_moral_virtue
    {H : Type} (habit virtue moral firm right measured : H → Prop) (v : H)
    (character : habit v ∧ virtue v ∧ moral v)
    (stability : ∀ h, habit h → firm h) (order : ∀ h, virtue h → right h)
    (participation : ∀ h, moral h → measured h) :
    (firm v ∧ right v ∧ measured v) ∧ ∃ h, firm h ∧ right h ∧ measured h := by
  have combined := And.intro (stability v character.1) (And.intro (order v character.2.1) (participation v character.2.2))
  exact ⟨combined,⟨v,combined⟩⟩

/-- Prudential discernment directs the application of reason in appetite.
Directing and being ordered by that direction differ even under the broad
interpretation of the names. -/
theorem essential_discernment_and_participated_order_remain_different_under_the_general_reading
    {H : Type} (discerns receives : H → Prop) (prudence appetite : H)
    (judges : discerns prudence) (appliedOrder : receives appetite) (distinct : ¬ discerns appetite) :
    prudence ≠ appetite ∧ receives appetite ∧ ¬ (∀ h, receives h → discerns h) :=
  ⟨fun eq => distinct (eq ▸ judges),appliedOrder,fun h => distinct (h appetite appliedOrder)⟩

/-- Shared steadiness in the exercise of two specific virtues can coexist
with different principal objects; the generic predicate cannot determine
which particular virtue has been exercised. -/
theorem common_firmness_in_two_special_virtues_leaves_open_whether_their_matter_is_pleasure_or_danger
    {H O : Type} (firm : H → Prop) (matter : H → O) (courage temperance : H)
    (first : firm courage) (second : firm temperance) (objects : matter courage ≠ matter temperance) :
    (firm courage ∧ firm temperance ∧ courage ≠ temperance) ∧ ¬ (∀ x y, firm x → firm y → matter x = matter y) :=
  ⟨MoralCardinalVirtues.special_matter_distinguishes_cardinal_habits firm matter courage temperance first second objects,
    fun same => objects (same courage temperance first second)⟩

/-- The argument from the harder exercise to the easier one is about
increased readiness. The second direction of comparison concerns a
different kind of difficulty, so it need not reverse the first ordering. -/
theorem restraint_and_steadfastness_can_each_prepare_the_other_without_identifying_their_primary_work
    {H A : Type} (betterAt : H → A → Prop) (trainedRestraint trainedFirmness : H → Prop)
    (restrainDaring resistPleasure : A) (p q : H)
    (first : trainedRestraint p) (second : trainedFirmness q)
    (restraintHelps : ∀ x, trainedRestraint x → betterAt x restrainDaring)
    (firmnessHelps : ∀ x, trainedFirmness x → betterAt x resistPleasure)
    (separate : restrainDaring ≠ resistPleasure) :
    betterAt p restrainDaring ∧ betterAt q resistPleasure ∧ restrainDaring ≠ resistPleasure :=
  ⟨restraintHelps p first,firmnessHelps q second,separate⟩

/-- Aristotle's knowing, choosing for the due end, and steadfastly acting
can all characterize one just deed and one temperate deed. Appropriating
each condition to a virtue cannot make it exclusive to that virtue. -/
theorem common_conditions_of_a_virtuous_deed_can_be_appropriated_without_fixing_its_specific_habit
    {A V : Type} (knows chooses forEnd firm : A → Prop) (habit : A → V) (a b : A)
    (first : knows a ∧ chooses a ∧ forEnd a ∧ firm a) (second : knows b ∧ chooses b ∧ forEnd b ∧ firm b)
    (different : habit a ≠ habit b) :
    (∃ x, knows x ∧ chooses x ∧ forEnd x ∧ firm x) ∧
    ¬ (∀ x y, (knows x ∧ chooses x ∧ forEnd x ∧ firm x) → (knows y ∧ chooses y ∧ forEnd y ∧ firm y) → habit x = habit y) :=
  ⟨⟨a,first⟩,fun collapse => different (collapse a b first second)⟩

end Aquinas.TheVirtuesThatLendOneAnotherTheirNames
