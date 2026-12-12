import Scholasticism.Aquinas.ReligionAsVirtue

namespace Aquinas.ReligionAndDevotion

/-- II-II.82.1, co.. Aquinas understands devotion as the willing readiness to give oneself to divine service. -/
theorem readiness_to_serve_is_an_act_of_will_before_external_performance
    {A : Type}
    (readyForService actOfWill alreadyExecuted : A → Prop)
    (offering : A)
    (devotion : readyForService offering)
    (volition : ∀ a, readyForService a → actOfWill a)
    (readinessOnly : ¬ alreadyExecuted offering) :
    actOfWill offering ∧ ¬ alreadyExecuted offering := ⟨volition offering devotion, readinessOnly⟩

/-- II-II.82.2, co.. Devotion is attached to religion because its readiness has the divine service that religion performs as its object. -/
theorem readiness_and_execution_can_belong_to_the_same_virtue_through_their_object
    {A G V : Type}
    (objectOf : A → G)
    (habitKind : A → V)
    (readiness performance : A)
    (commonService : objectOf readiness = objectOf performance)
    (formalGround : ∀ a b, objectOf a = objectOf b → habitKind a = habitKind b) :
    habitKind readiness = habitKind performance := formalGround readiness performance commonService

/-- II-II.82.3, co.. Alongside the good received from God, Aquinas considers one’s own need as a motive for reliance that excludes presumption. -/
theorem contemplation_of_ones_need_can_remove_an_impediment_to_devotion
    {P : Type}
    (seesNeed reliesOnGod presumesSelfSufficiency : P → Prop)
    (worshipper : P)
    (reflection : seesNeed worshipper)
    (dependence : ∀ p, seesNeed p → reliesOnGod p)
    (exclusion : ∀ p, reliesOnGod p → ¬ presumesSelfSufficiency p) :
    ¬ presumesSelfSufficiency worshipper := exclusion worshipper (dependence worshipper reflection)

/-- II-II.82.4, co.. The objects of the principal joy and of the accompanying sorrow differ, preserving their conjunction in one act of devotion. -/
theorem joy_in_divine_help_can_coexist_with_sorrow_over_ones_defects
    {P : Type}
    (hopesInDivineAid seesDefect rejoices grieves : P → Prop)
    (person : P)
    (hope : hopesInDivineAid person)
    (defect : seesDefect person)
    (consolation : ∀ p, hopesInDivineAid p → rejoices p)
    (sorrow : ∀ p, seesDefect p → grieves p) :
    rejoices person ∧ grieves person := ⟨consolation person hope, sorrow person defect⟩

end Aquinas.ReligionAndDevotion
