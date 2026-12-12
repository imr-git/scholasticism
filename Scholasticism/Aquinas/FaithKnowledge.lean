import Scholasticism.Aquinas.FaithUnderstanding

namespace Aquinas.FaithKnowledge

/-- II-II.9.1, co.. A proper grasp of what is proposed still calls for judgment distinguishing what is credible from what ought not be accepted. -/
theorem perfect_assent_needs_discrimination_as_well_as_apprehension
    {A : Type}
    (perfectAssent grasps discerns giftOfKnowledge : A → Prop)
    (a : A)
    (assent : perfectAssent a)
    (judgmentRule : ∀ x, perfectAssent x → grasps x ∧ discerns x)
    (gift : ∀ x, discerns x → giftOfKnowledge x) :
    grasps a ∧ giftOfKnowledge a := ⟨(judgmentRule a assent).1, gift a (judgmentRule a assent).2⟩

/-- II-II.9.2, co.. Judging by the highest cause and by created causes gives two different offices for certain judgment. -/
theorem judgment_by_secondary_causes_distinguishes_knowledge_from_wisdom
    {G C : Type}
    (criterion : G → C)
    (wisdom knowledge : G)
    (causes : criterion wisdom ≠ criterion knowledge) :
    wisdom ≠ knowledge := fun h => causes (congrArg criterion h)

/-- II-II.9.3, co.. Knowledge of what ought to be believed extends secondarily to what must be done in the light of that teaching. -/
theorem speculative_judgment_guides_action_through_faith_working_in_love
    {A C : Type}
    (rightlyBelieved : C → Prop)
    (applies directs : C → A → Prop)
    (teaching : C)
    (deed : A)
    (judgmentOfFaith : rightlyBelieved teaching)
    (relevance : applies teaching deed)
    (action : ∀ c a, rightlyBelieved c → applies c a → directs c a) :
    directs teaching deed := action teaching deed judgmentOfFaith relevance

/-- II-II.9.4, co.. Recognition of the loss incurred by making a finite good ultimate explains the beatitude of mourning associated with knowledge. -/
theorem a_right_estimate_of_creatures_can_give_rise_to_mourning
    {A : Type}
    (judgesCreatures recognizesLoss mourns : A → Prop)
    (a : A)
    (knowledge : judgesCreatures a)
    (diagnosis : ∀ x, judgesCreatures x → recognizesLoss x)
    (sorrow : ∀ x, recognizesLoss x → mourns x) :
    mourns a := sorrow a (diagnosis a knowledge)

end Aquinas.FaithKnowledge
