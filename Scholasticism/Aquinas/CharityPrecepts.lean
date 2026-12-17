import Scholasticism.Aquinas.CharityAndScandal

namespace Aquinas.CharityPrecepts

/-- II-II.44.1, co.. Aquinas explains the standing of the command of charity by the priority of the end over what is required for its sake. -/
theorem the_final_good_is_owed_in_its_own_right_and_ranks_before_a_means
    {G : Type}
    (endInItself instrument : G → Prop)
    (priority : G → G → Prop)
    (love observance : G)
    (final : endInItself love)
    (means : instrument observance)
    (orderOfDebt : ∀ x y, endInItself x → instrument y → priority x y) :
    priority love observance := orderOfDebt love observance final means


inductive Precept where
  | loveGod
  | loveNeighbor
  deriving DecidableEq

/-- A single lesson explicitly states only the first precept. Its
application to the neighbor is one consequence Aquinas names. -/
def Presented (p : Precept) : Prop := p = .loveGod

inductive InTeaching : Precept → Prop where
  | stated {p} : Presented p → InTeaching p
  | neighborFromGod : InTeaching .loveGod → InTeaching .loveNeighbor

/-- II-II.44.2, co. Aquinas compares precepts to principles in a science and explains separate teaching of neighbor love to learners who do not yet see the consequence. -/
theorem a_consequence_of_a_precept_need_not_have_been_expressly_presented :
    InTeaching .loveNeighbor ∧ ¬ Presented .loveNeighbor := by
  constructor
  · exact .neighborFromGod (.stated rfl)
  · simp [Presented]

/-- II-II.44.3, co.. Given the division of the relevant objects, love of God as end and of neighbor for God cover the two parts. -/
theorem two_precepts_cover_love_under_end_and_reference_to_the_end
    {P : Type}
    (finalObject lovedForEnd commanded : P → Prop)
    (person : P)
    (division : finalObject person ∨ lovedForEnd person)
    (first : ∀ p, finalObject p → commanded p)
    (second : ∀ p, lovedForEnd p → commanded p) :
    commanded person := division.elim (first person) (second person)

/-- II-II.44.4, co.. The final end is the measure to which the remaining acts of life are referred in the precept of loving with the whole heart. -/
theorem reserving_a_contrary_end_conflicts_with_wholehearted_final_love
    {A : Type}
    (refersToGod reservedAgainst : A → Prop)
    (act : A)
    (withheld : reservedAgainst act)
    (incompatibility : ∀ a, reservedAgainst a → ¬ refersToGod a) :
    ¬ (∀ a, refersToGod a) := fun whole => incompatibility act withheld (whole act)

/-- II-II.44.5, co.. Heart, mind, and strength can denote distinct powers whose acts receive a common final reference in the precept. -/
theorem different_scriptural_lists_can_converge_on_the_powers_of_one_person
    {P G : Type}
    (powerOfPerson : P → Prop)
    (referredTo : P → G → Prop)
    (heart mind strength : P)
    (god : G)
    (powers : powerOfPerson heart ∧ powerOfPerson mind ∧ powerOfPerson strength)
    (order : ∀ p, powerOfPerson p → referredTo p god) :
    referredTo heart god ∧ referredTo mind god ∧ referredTo strength god := ⟨order heart powers.1, order mind powers.2.1, order strength powers.2.2⟩

/-- II-II.44.6, co.. An act can remain ordered to the lawgiver’s end before that end is perfectly attained. -/
theorem an_agent_can_observe_a_precept_while_still_approaching_its_final_fulfillment
    {A : Type}
    (orderedToEnd reachesEnd : A → Prop)
    (pilgrim : A)
    (onTheWay : orderedToEnd pilgrim)
    (incomplete : ¬ reachesEnd pilgrim) :
    ¬ (∀ x, orderedToEnd x → reachesEnd x) := fun h => incomplete (h pilgrim onTheWay)

/-- II-II.44.7, co.. The command to love the neighbor as oneself includes willing the neighbor a good that belongs to that neighbor. -/
theorem wishing_the_neighbor_good_for_the_neighbors_sake_fulfills_one_part_of_the_comparison
    {P G : Type}
    (goodFor : G → P → Prop)
    (wishesFor : P → P → G → Prop)
    (lover neighbor : P)
    (good : G)
    (benefit : goodFor good neighbor)
    (benevolence : ∀ p g, goodFor g p → wishesFor lover p g) :
    ∃ g, goodFor g neighbor ∧ wishesFor lover neighbor g := ⟨good, benefit, benevolence neighbor good benefit⟩

/-- II-II.44.8, co.. When proportion to the object belongs to acting virtuously, an obligation to act in that way includes keeping this proportion. -/
theorem the_precept_of_a_virtuous_act_includes_its_constitutive_order
    {A : Type}
    (underPrecept virtuousInMode rightlyOrdered : A → Prop)
    (act : A)
    (law : underPrecept act)
    (specification : ∀ a, underPrecept a → virtuousInMode a)
    (order : ∀ a, virtuousInMode a → rightlyOrdered a) :
    rightlyOrdered act := order act (specification act law)

end Aquinas.CharityPrecepts
