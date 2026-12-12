import Scholasticism.Aquinas.SpiritualGoodsAndSale

namespace Aquinas.PietyAndRelations

/-- II-II.101.1, co.. Aquinas extends honor paid to parents toward the kin related through them. -/
theorem descent_from_common_parents_extends_the_scope_of_familial_piety
    {P : Type}
    (sharesParent : P → P → Prop)
    (isKinsman liesWithinPiety : P → Prop)
    (speaker relative : P)
    (descent : sharesParent speaker relative)
    (kinship : ∀ q, sharesParent speaker q → isKinsman q)
    (extension : ∀ q, isKinsman q → liesWithinPiety q) :
    liesWithinPiety relative := extension relative (kinship relative descent)

/-- II-II.101.2, co.. Honor follows from parenthood itself, while the particular need of a parent gives rise to material support. -/
theorem need_can_add_support_to_the_honor_owed_a_parent
    {P : Type}
    (parent inNeed owedHonor owedSupport : P → Prop)
    (person : P)
    (kinship : parent person)
    (poverty : inNeed person)
    (honor : ∀ p, parent p → owedHonor p)
    (support : ∀ p, parent p → inNeed p → owedSupport p) :
    owedHonor person ∧ owedSupport person := ⟨honor person kinship, support person kinship poverty⟩

/-- II-II.101.3, co.. Being a proximate principle of life or upbringing supplies a special ground for rendering honor. -/
theorem a_connatural_principle_gives_piety_its_proper_kind_of_debt
    {P : Type}
    (proximateOrigin properPietalDebt owesDistinctService : P → Prop)
    (parent : P)
    (origin : proximateOrigin parent)
    (debt : ∀ p, proximateOrigin p → properPietalDebt p)
    (office : ∀ p, properPietalDebt p → owesDistinctService p) :
    owesDistinctService parent := office parent (debt parent origin)

/-- II-II.101.4, co.. Aquinas treats the agreement of virtues through the circumstances delimiting each virtuous act. -/
theorem an_apparent_duty_to_parents_falls_outside_piety_if_it_obstructs_divine_service
    {A : Type}
    (actOfPiety respectsDivineService obstructsDivineService : A → Prop)
    (demand : A)
    (circumstances : ∀ a, actOfPiety a → respectsDivineService a)
    (clash : ∀ a, obstructsDivineService a → ¬ respectsDivineService a)
    (obstruction : obstructsDivineService demand) :
    ¬ actOfPiety demand := fun h => clash demand obstruction (circumstances demand h)

end Aquinas.PietyAndRelations
