import Scholasticism.Aquinas.JusticeAsVirtue

namespace Aquinas.JusticeAndInjustice

/-- II-II.59.1, co.. Aquinas locates particular injustice in wanting more than an appropriate share of a benefit or less than an appropriate share of a burden. -/
theorem unjust_preference_can_apply_to_benefits_and_burdens_in_opposite_directions
    {A : Type}
    (excessiveBenefit deficientBurden departsFromShare : A → Prop)
    (distribution : A)
    (disorder : excessiveBenefit distribution ∨ deficientBurden distribution)
    (gain : ∀ a, excessiveBenefit a → departsFromShare a)
    (avoidance : ∀ a, deficientBurden a → departsFromShare a) :
    departsFromShare distribution := disorder.elim (gain distribution) (avoidance distribution)

/-- II-II.59.2, co.. Material inequality alone does not establish an agent’s disposition to choose injustice. -/
theorem an_unintended_unequal_outcome_can_occur_without_a_settled_unjust_choice
    {A : Type}
    (unequal chosenAsUnjust actsFromUnjustHabit : A → Prop)
    (errorCase : A)
    (result : unequal errorCase)
    (inadvertence : ¬ chosenAsUnjust errorCase)
    (habit : ∀ a, actsFromUnjustHabit a → chosenAsUnjust a) :
    unequal errorCase ∧ ¬ actsFromUnjustHabit errorCase := ⟨result, fun h => inadvertence (habit errorCase h)⟩

/-- II-II.59.3, co.. A person who willingly gives more than was owed distinguishes a loss in amount from formally suffering injustice against the will. -/
theorem a_voluntary_gift_beyond_a_debt_is_not_involuntary_loss
    {A : Type}
    (givesExtra willing formallySuffersWrong : A → Prop)
    (gift : A)
    (generosity : givesExtra gift)
    (consent : willing gift)
    (passiveWrong : ∀ a, formallySuffersWrong a → ¬ willing a) :
    givesExtra gift ∧ ¬ formallySuffersWrong gift := ⟨generosity, fun h => passiveWrong gift h consent⟩

/-- II-II.59.4, co.. Aquinas’s conclusion about mortal gravity in kind proceeds through the injury to the other person and its opposition to charity. -/
theorem injustice_opposes_the_neighbors_good_that_charity_wills
    {A P : Type}
    (unjust opposedToCharity mortalInKind : A → Prop)
    (harms : A → P → Prop)
    (act : A)
    (wrong : unjust act)
    (injury : ∀ a, unjust a → ∃ p, harms a p)
    (charity : ∀ a p, harms a p → opposedToCharity a)
    (life : ∀ a, opposedToCharity a → mortalInKind a) :
    mortalInKind act := by obtain ⟨p, damaged⟩ := injury act wrong; exact life act (charity act p damaged)

end Aquinas.JusticeAndInjustice
