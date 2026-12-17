import Scholasticism.Aquinas.FaintheartednessAndCapacity

namespace Aquinas.MagnificenceAndExpense

/-- II-II.134.1, co.. The argument for magnificence as a virtue concerns excellence in great work rather than the mere magnitude of spending. -/
theorem achievement_proportionate_to_the_height_of_a_power_exemplifies_perfection
    {A : Type}
    (greatFittingWork realizesPowerWell perfective : A → Prop)
    (work : A)
    (excellence : greatFittingWork work)
    (capacity : ∀ a, greatFittingWork a → realizesPowerWell a)
    (perfection : ∀ a, realizesPowerWell a → perfective a) :
    perfective work := perfection work (capacity work excellence)

/-- II-II.134.2, co.. The special virtue of magnificence concerns making great external works, while doing something great admits a wider sense. -/
theorem making_in_the_technical_sense_has_a_narrower_extension_than_action_in_general
    {A : Type}
    (greatAction externalProduct technicalMaking : A → Prop)
    (contemplation : A)
    (great : greatAction contemplation)
    (immanent : ¬ externalProduct contemplation)
    (production : ∀ a, technicalMaking a → externalProduct a) :
    ∃ a, greatAction a ∧ ¬ technicalMaking a := ⟨contemplation, great, fun h => immanent (production contemplation h)⟩

/-- II-II.134.3, co.. Aquinas takes proportional expenditure as a condition of executing a great work suitably. -/
theorem the_required_expense_is_measured_by_the_work_to_be_done
    {A : Type}
    (completedSuitably resourcesProportionate plannedGreatWork : A → Prop)
    (project : A)
    (ambition : plannedGreatWork project)
    (deficiency : ¬ resourcesProportionate project)
    (cost : ∀ a, completedSuitably a → resourcesProportionate a) :
    ∃ a, plannedGreatWork a ∧ ¬ completedSuitably a := ⟨project, ambition, fun h => deficiency (cost project h)⟩

/-- II-II.134.4, co.. Aquinas’s comparison turns on an arduous object shared in form, with loss of resources a lesser matter than personal mortal danger. -/
theorem the_difficulty_of_great_expenditure_explains_an_alliance_with_fortitude
    {V : Type}
    (treatsArduous lesserThanMortalDanger alliedToFortitude : V → Prop)
    (magnificence : V)
    (difficulty : treatsArduous magnificence)
    (resources : lesserThanMortalDanger magnificence)
    (analogy : ∀ v, treatsArduous v → lesserThanMortalDanger v → alliedToFortitude v) :
    alliedToFortitude magnificence := analogy magnificence difficulty resources

end Aquinas.MagnificenceAndExpense
