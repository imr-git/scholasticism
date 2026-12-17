import Scholasticism.Aquinas.CharityAndAcedia

namespace Aquinas.CharityAndEnvy

/-- II-II.36.1, co.. Envious sorrow is intelligible under the comparative estimate that the neighbor’s excellence diminishes the agent’s own glory. -/
theorem anothers_excellence_can_be_seen_as_a_loss_of_ones_own_standing
    {G : Type}
    (neighborGood appearsToReduceStanding causeOfSorrow : G → Prop)
    (distinction : G)
    (good : neighborGood distinction)
    (comparison : appearsToReduceStanding distinction)
    (appraisal : ∀ g, appearsToReduceStanding g → causeOfSorrow g) :
    ∃ g, neighborGood g ∧ causeOfSorrow g := ⟨distinction, good, appraisal distinction comparison⟩

/-- II-II.36.2, co.. A person can grieve because a good might be used to cause injury, without grieving because the other exceeds them in good. -/
theorem sorrow_at_someones_dangerous_power_need_not_be_envy
    {A : Type}
    (fearsHarm resentsExcellence envious : A → Prop)
    (concern : A)
    (danger : fearsHarm concern)
    (noRivalry : ¬ resentsExcellence concern)
    (formalObject : ∀ a, envious a → resentsExcellence a) :
    fearsHarm concern ∧ ¬ envious concern := ⟨danger, fun h => noRivalry (formalObject concern h)⟩

/-- II-II.36.3, co.. Deliberately grieving over the very good that charity welcomes is contrary to charity under that description. -/
theorem envy_and_charitys_joy_have_opposed_objects_of_response
    {A G : Type}
    (grievesAt rejoicesAt : A → G → Prop)
    (envious charitable : A)
    (neighborGood : G)
    (sorrow : grievesAt envious neighborGood)
    (joy : rejoicesAt charitable neighborGood)
    (opposition : ∀ a g, grievesAt a g → ¬ rejoicesAt a g) :
    envious ≠ charitable := fun h => opposition charitable neighborGood (h ▸ sorrow) joy

/-- II-II.36.4, co.. The argument about capital acedia applies to a different good when envy supplies the sorrow from which a further act seeks escape. -/
theorem envy_can_generate_actions_aimed_at_escaping_its_sorrow
    {V A : Type}
    (causesSorrow : V → Prop)
    (seeksEscapeFrom : A → V → Prop)
    (motivates : V → A → Prop)
    (envy : V)
    (furtherAct : A)
    (burden : causesSorrow envy)
    (escape : seeksEscapeFrom furtherAct envy)
    (endReason : ∀ v a, causesSorrow v → seeksEscapeFrom a v → motivates v a) :
    ∃ a, motivates envy a := CharityAndAcedia.avoidance_of_an_oppressive_sorrow_can_generate_a_further_fault causesSorrow seeksEscapeFrom motivates envy furtherAct burden escape endReason

end Aquinas.CharityAndEnvy
