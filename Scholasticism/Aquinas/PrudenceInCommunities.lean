import Scholasticism.Aquinas.PrudenceIntegralParts

namespace Aquinas.PrudenceInCommunities

/-- II-II.50.1, co.. The range of a ruler’s office includes ends shared across the community, distinguishing it from an exclusively private concern. -/
theorem governance_of_a_whole_community_extends_to_more_than_a_private_end
    {E : Type}
    (publicOffice privateConcern : E → Prop)
    (commonGood : E)
    (governance : publicOffice commonGood)
    (exceedsIndividual : ¬ privateConcern commonGood) :
    ¬ (∀ e, publicOffice e → privateConcern e) := fun h => exceedsIndividual (h commonGood governance)

/-- II-II.50.2, co.. Aquinas contrasts how a rational person receives direction with how an inanimate instrument is moved. -/
theorem political_obedience_can_exercise_the_citizens_own_practical_judgment
    {P : Type}
    (directed reasonsAboutAct : P → Prop)
    (citizen : P)
    (publicDirection : directed citizen)
    (ownJudgment : reasonsAboutAct citizen) :
    ¬ (∀ p, directed p → ¬ reasonsAboutAct p) := PrudenceInAction.being_governed_does_not_remove_an_agents_own_practical_judgment directed reasonsAboutAct citizen publicDirection ownJudgment

/-- II-II.50.3, co.. The good of a household furnishes an intermediate scope between the life of an individual and that of a whole city. -/
theorem a_household_common_end_can_differ_from_both_private_and_civic_ends
    {E : Type}
    (own house city : E)
    (beyondPrivate : house ≠ own)
    (narrowerThanCity : house ≠ city) :
    ∃ e, e ≠ own ∧ e ≠ city := ⟨house, beyondPrivate, narrowerThanCity⟩

/-- II-II.50.4, co.. Aquinas’s comparison of political and military prudence concerns the difference between arranging a community’s life and preserving it from loss. -/
theorem preserving_a_common_good_and_setting_its_order_are_distinct_offices
    {O E : Type}
    (officeEnd : O → E)
    (governance defense : O)
    (ordering preserving : E)
    (publicOrder : officeEnd governance = ordering)
    (preservation : officeEnd defense = preserving)
    (offices : ordering ≠ preserving) :
    governance ≠ defense := fun h => offices (publicOrder.symm.trans ((congrArg officeEnd h).trans preservation))

end Aquinas.PrudenceInCommunities
