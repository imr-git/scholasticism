import Scholasticism.Aquinas.MoralTemptation

namespace Aquinas.MoralOriginalTransmission

/-- I-II.81.1. Given the fallen state of a common nature, the recipient of that nature receives its disorder under that description. -/
theorem the_disorder_of_shared_nature_reaches_its_recipients
    {P N : Type}
    (receives : P → N → Prop)
    (deprived : N → Prop)
    (inheritsDefect : P → Prop)
    (p : P)
    (humanNature : N)
    (generation : receives p humanNature)
    (fall : deprived humanNature)
    (propagation : ∀ x n, receives x n → deprived n → inheritsDefect x) :
    inheritsDefect p := propagation p humanNature generation fall

/-- I-II.81.2. Ordinary personal acts do not deprive common human nature of the gift which the first fault removed. -/
theorem a_fault_personal_to_a_parent_is_not_naturally_transmitted
    {A : Type}
    (personalOnly affectsCommonNature transmissible : A → Prop)
    (laterFault : A)
    (scopeOfAct : personalOnly laterFault)
    (nature : ∀ x, personalOnly x → ¬ affectsCommonNature x)
    (transmission : ∀ x, transmissible x → affectsCommonNature x) :
    ¬ transmissible laterFault := fun h => nature laterFault scopeOfAct (transmission laterFault h)

/-- I-II.81.3. In Aquinas’s analogy, just as a voluntary motion reaches each member it moves, the common deficiency reaches those within the relevant generative relation. -/
theorem transmission_extends_to_the_domain_of_generation
    {P : Type}
    (inGenerativeLine receivesNature inheritsDefect : P → Prop)
    (scopeOfOrigin : ∀ p, inGenerativeLine p → receivesNature p)
    (commonDefect : ∀ p, receivesNature p → inheritsDefect p) :
    ∀ p, inGenerativeLine p → inheritsDefect p := fun p line => commonDefect p (scopeOfOrigin p line)

/-- I-II.81.4. An individual formed from human material without the stipulated active generative line falls outside the proposed mechanism of transmission. -/
theorem material_derivation_alone_is_insufficient_for_transmission
    {P : Type}
    (material activeLine contracts : P → Prop)
    (p : P)
    (flesh : material p)
    (formation : ¬ activeLine p)
    (mode : ∀ x, contracts x → activeLine x) :
    material p ∧ ¬ contracts p := ⟨flesh, fun h => formation (mode p h)⟩

/-- I-II.81.5. Under Aquinas’s Aristotelian premise assigning active generation to the father, the hypothetical maternal fault alone does not supply the designated causal line. -/
theorem the_parental_counterfactual_depends_on_the_historical_generation_model
    {P : Type}
    (paternalFault activeLineFromFallenParent contracts : P → Prop)
    (child : P)
    (counterfactual : ¬ paternalFault child)
    (historicalModel : ∀ x, activeLineFromFallenParent x → paternalFault x)
    (transmission : ∀ x, contracts x → activeLineFromFallenParent x) :
    ¬ contracts child := fun h => counterfactual (historicalModel child (transmission child h))

end Aquinas.MoralOriginalTransmission
