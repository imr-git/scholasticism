import Scholasticism.Aquinas.PrudenceCounselAndJudgment

namespace Aquinas.PrudenceGiftOfCounsel

/-- II-II.52.1, co.. Aquinas maintains that divine motion takes account of the mode of the creature moved, so a rational agent can be guided in deliberating. -/
theorem divine_guidance_can_move_a_rational_agent_through_its_own_inquiry
    {P : Type}
    (rational movedBySpirit counselsUnderGuidance : P → Prop)
    (person : P)
    (agent : rational person)
    (motion : movedBySpirit person)
    (creaturelyMode : ∀ p, rational p → movedBySpirit p → counselsUnderGuidance p) :
    counselsUnderGuidance person := creaturelyMode person agent motion

/-- II-II.52.2, co.. The gift of counsel assists prudence when the judgment governing an act receives direction from a higher principle. -/
theorem guidance_by_a_higher_rule_can_perfect_practical_reason
    {A : Type}
    (divinelyGuided orderedByHigherRule betterDirected : A → Prop)
    (act : A)
    (counsel : divinelyGuided act)
    (rule : ∀ a, divinelyGuided a → orderedByHigherRule a)
    (help : ∀ a, orderedByHigherRule a → betterDirected a) :
    betterDirected act := help act (rule act counsel)

/-- II-II.52.3, co.. Aquinas distinguishes the blessed person’s possession of the end from knowledge of particular matters in which divine instruction can continue. -/
theorem knowing_the_end_does_not_exhaust_knowledge_of_every_particular_action
    {P A : Type}
    (enjoysEnd : P → Prop)
    (alreadyKnows mayBeTaught : P → A → Prop)
    (blessed : P)
    (particular : A)
    (fulfillment : enjoysEnd blessed)
    (limit : ¬ alreadyKnows blessed particular)
    (instruction : mayBeTaught blessed particular) :
    enjoysEnd blessed ∧ (∃ a, ¬ alreadyKnows blessed a ∧ mayBeTaught blessed a) := ⟨fulfillment, particular, limit, instruction⟩

/-- II-II.52.4, co.. The beatitude of mercy corresponds to counsel insofar as counsel directs the choice of a means toward an end. -/
theorem the_gift_can_direct_a_merciful_act_which_mercy_elicits
    {V A : Type}
    (directs elicits : V → A → Prop)
    (counsel mercy : V)
    (assistance : A)
    (choice : directs counsel assistance)
    (compassion : elicits mercy assistance)
    (distinctOffice : ¬ elicits counsel assistance) :
    counsel ≠ mercy ∧ directs counsel assistance := ⟨fun h => distinctOffice (h.symm ▸ compassion), choice⟩

end Aquinas.PrudenceGiftOfCounsel
