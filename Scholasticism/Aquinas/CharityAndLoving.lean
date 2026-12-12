import Scholasticism.Aquinas.CharityAndOrder

namespace Aquinas.CharityAndLoving

/-- II-II.27.1, co.. The example of a mother wishing her child well without receiving a response distinguishes her virtuous act from a benefit received. -/
theorem loving_can_be_exercised_without_being_loved_in_return
    {P : Type}
    (loves : P → P → Prop)
    (mother child : P)
    (care : loves mother child)
    (unanswered : ¬ loves child mother) :
    ¬ (∀ a b, loves a b → loves b a) := fun reciprocal => unanswered (reciprocal mother child care)

/-- II-II.27.2, co.. One can wish a stranger good without the affective union that Aquinas adds to benevolence in his account of love. -/
theorem benevolence_without_affective_union_does_not_suffice_for_the_act_of_love
    {P : Type}
    (wishesWell united charitableLove : P → Prop)
    (stranger : P)
    (goodwill : wishesWell stranger)
    (distance : ¬ united stranger)
    (affection : ∀ p, charitableLove p → united p) :
    wishesWell stranger ∧ ¬ charitableLove stranger := ⟨goodwill, fun h => distance (affection stranger h)⟩

/-- II-II.27.3, co.. A divine benefit can occasion a person’s love of God even though divine goodness does not derive from the benefit. -/
theorem a_benefit_can_dispose_the_lover_without_causing_divine_goodness
    {G : Type}
    (disposesLover sourceOfDivineGoodness : G → Prop)
    (gift : G)
    (gratitude : disposesLover gift)
    (independence : ¬ sourceOfDivineGoodness gift) :
    ¬ (∀ g, disposesLover g → sourceOfDivineGoodness g) := fun h => independence (h gift gratitude)

/-- II-II.27.4, co.. The order by which an effect leads us to know God does not require us to love the effect as the ultimate object. -/
theorem knowing_a_cause_through_effects_allows_direct_love_of_the_cause
    {P : Type}
    (learnsThroughEffect lovesGodDirectly : P → Prop)
    (pilgrim : P)
    (knowledge : learnsThroughEffect pilgrim)
    (appetite : lovesGodDirectly pilgrim) :
    ¬ (∀ p, learnsThroughEffect p → ¬ lovesGodDirectly p) := fun h => h pilgrim knowledge appetite

/-- II-II.27.5, co. The distinction between loving with one’s whole power and loving as much as God is lovable uses the earlier proof of the finite lover’s limit. -/
theorem wholehearted_finite_love_does_not_exhaust_divine_lovableness
    {A : Type} (finite infiniteMeasure exhausts wholehearted : A → Prop) (act : A)
    (whole : wholehearted act) (creature : finite act)
    (finitude : ∀ a, finite a → ¬ infiniteMeasure a)
    (divineGoodness : ∀ a, exhausts a → infiniteMeasure a) :
    wholehearted act ∧ ¬ exhausts act :=
  ⟨whole, CharityAndGrowth.finite_love_cannot_exhaust_an_infinitely_lovable_object
    finite infiniteMeasure exhausts act creature finitude divineGoodness⟩

/-- II-II.27.6, co.. Aquinas treats divine goodness as the measure of love, hence a closer approach to it counts as improvement in the act. -/
theorem approaching_the_measure_of_love_cannot_class_as_overshooting_it
    {A : Type}
    (nearerRule improves overshoots : A → A → Prop)
    (first second : A)
    (advance : nearerRule second first)
    (measure : ∀ a b, nearerRule a b → improves a b)
    (goodness : ∀ a b, improves a b → ¬ overshoots a b) :
    ¬ overshoots second first := goodness second first (measure second first advance)

/-- II-II.27.7, co.. Love reaching as far as an enemy displays one dimension of strength, while love for a close friend can have greater intensity in its exercise. -/
theorem greater_reach_in_enemy_love_and_greater_intensity_in_friendship_can_coexist
    {A : Type}
    (reachesFurther moreIntense : A → A → Prop)
    (enemyLove friendLove : A)
    (difficulty : reachesFurther enemyLove friendLove)
    (proximity : moreIntense friendLove enemyLove)
    (asymmetry : ∀ x y, moreIntense x y → ¬ moreIntense y x) :
    ¬ (∀ x y, reachesFurther x y → moreIntense x y) := fun h => asymmetry friendLove enemyLove proximity (h enemyLove friendLove difficulty)

/-- II-II.27.8, co.. A person who loves the neighbor for God’s sake exercises both dimensions of the command, making the comparison with isolated profession precise. -/
theorem love_of_neighbor_for_gods_sake_executes_the_command_of_divine_love
    {A : Type}
    (lovesNeighborForGod lovesGod lovesNeighbor : A → Prop)
    (person : A)
    (extension : lovesNeighborForGod person)
    (ground : ∀ p, lovesNeighborForGod p → lovesGod p)
    (neighbor : ∀ p, lovesNeighborForGod p → lovesNeighbor p) :
    lovesGod person ∧ lovesNeighbor person := ⟨ground person extension, neighbor person extension⟩

end Aquinas.CharityAndLoving
