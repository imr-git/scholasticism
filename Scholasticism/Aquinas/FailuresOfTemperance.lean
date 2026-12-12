import Scholasticism.Aquinas.TemperanceAndMeasure

namespace Aquinas.FailuresOfTemperance

/-- II-II.142.1, co.. Aquinas distinguishes avoidance of pleasure that obstructs necessary activity from abstention ordered by a rational purpose. -/
theorem a_reasoned_abstention_can_differ_from_refusal_of_what_life_requires
    {A : Type}
    (abstains meetsNeed culpablyInsensible : A → Prop)
    (act : A)
    (restraint : abstains act)
    (fitting : meetsNeed act)
    (defect : ∀ a, culpablyInsensible a → ¬ meetsNeed a) :
    ∃ a, abstains a ∧ ¬ culpablyInsensible a := ⟨act, restraint, fun h => defect act h fitting⟩

/-- II-II.142.2, co.. One ground for Aquinas’s comparison of appetite to a child is the need for regulation when indulgence strengthens an appetite. -/
theorem unchecked_desire_can_grow_by_being_indulged
    {A : Type}
    (indulgedWithoutMeasure strongerAppetite needsGuidance : A → Prop)
    (desire : A)
    (indulgence : indulgedWithoutMeasure desire)
    (growth : ∀ a, indulgedWithoutMeasure a → strongerAppetite a)
    (rule : ∀ a, strongerAppetite a → needsGuidance a) :
    needsGuidance desire := rule desire (growth desire indulgence)

/-- II-II.142.3, co.. Aquinas includes availability of ordinary practice among his grounds for comparing intemperance and cowardice. -/
theorem more_frequent_opportunity_for_practice_enters_the_comparison_with_fear
    {A : Type}
    (ordinarySafeOccasionsForPractice rarerDangerousOccasions : A → Prop)
    (temptation mortalDanger : A)
    (daily : ordinarySafeOccasionsForPractice temptation)
    (rare : rarerDangerousOccasions mortalDanger)
    (distinction : ∀ a, rarerDangerousOccasions a → ¬ ordinarySafeOccasionsForPractice a) :
    temptation ≠ mortalDanger := fun h => distinction mortalDanger rare (h ▸ daily)

/-- II-II.142.4, co.. In Aquinas’s account intemperance especially obscures the rational order through which a human act is morally beautiful. -/
theorem the_loss_of_rational_measure_explains_a_ground_of_reproach
    {A : Type}
    (obscuresRationalMeasure lacksMoralBeauty reproachable : A → Prop)
    (excess : A)
    (appearance : obscuresRationalMeasure excess)
    (beauty : ∀ a, obscuresRationalMeasure a → lacksMoralBeauty a)
    (reproach : ∀ a, lacksMoralBeauty a → reproachable a) :
    reproachable excess := reproach excess (beauty excess appearance)

end Aquinas.FailuresOfTemperance
