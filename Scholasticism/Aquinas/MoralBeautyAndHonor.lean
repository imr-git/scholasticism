import Scholasticism.Aquinas.ShameAndReproach

namespace Aquinas.MoralBeautyAndHonor

/-- II-II.145.1, co.. Aquinas connects the name honestas to worthiness of honor, which answers to excellence. -/
theorem virtue_can_be_called_honorable_through_the_excellence_it_realizes
    {A : Type}
    (displaysVirtue displaysExcellence worthyOfHonor : A → Prop)
    (act : A)
    (virtue : displaysVirtue act)
    (perfection : ∀ a, displaysVirtue a → displaysExcellence a)
    (dueHonor : ∀ a, displaysExcellence a → worthyOfHonor a) :
    worthyOfHonor act := dueHonor act (perfection act virtue)

/-- II-II.145.2, co.. Aquinas applies Dionysius’s account of proportion and clarity to morally ordered conduct. -/
theorem rational_proportion_and_clarity_ground_the_analogy_of_spiritual_beauty
    {A : Type}
    (reasonOrders radiatesReason proportionateClear spirituallyBeautiful : A → Prop)
    (act : A)
    (order : reasonOrders act)
    (clarity : radiatesReason act)
    (fitting : ∀ a, reasonOrders a → radiatesReason a → proportionateClear a)
    (beauty : ∀ a, proportionateClear a → spirituallyBeautiful a) :
    spirituallyBeautiful act := beauty act (fitting act order clarity)

/-- II-II.145.3, co.. Aquinas permits something pleasant without the rational beauty under which he calls an act honorable. -/
theorem honorable_and_pleasant_can_coincide_without_being_coextensive
    {A : Type}
    (honorable pleasant : A → Prop)
    (disorderedDelight : A)
    (attraction : pleasant disorderedDelight)
    (defect : ¬ honorable disorderedDelight)
    (naturalFitness : ∀ a, honorable a → pleasant a) :
    (∀ a, honorable a → pleasant a) ∧ ¬ (∀ a, pleasant a → honorable a) := ⟨naturalFitness, fun h => defect (h disorderedDelight attraction)⟩

/-- II-II.145.4, co.. The article understands love of rational beauty as a condition of temperance, as distinguished in the earlier classification. -/
theorem moral_beauty_can_be_integral_to_temperance_as_a_condition
    {A : Type}
    (temperate lovesMoralBeauty rejectsDeformity : A → Prop)
    (act : A)
    (virtue : temperate act)
    (beauty : ∀ a, temperate a → lovesMoralBeauty a)
    (opposition : ∀ a, lovesMoralBeauty a → rejectsDeformity a) :
    rejectsDeformity act := opposition act (beauty act virtue)

end Aquinas.MoralBeautyAndHonor
