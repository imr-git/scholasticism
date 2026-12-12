import Scholasticism.Aquinas.VowsAndPromise

namespace Aquinas.OathsAndTestimony

/-- II-II.89.1, co.. Aquinas distinguishes the access of a witness from a demonstration of necessity. -/
theorem infallible_testimony_can_address_a_contingent_fact_outside_a_human_witnesses_knowledge
    {P F : Type}
    (knows : P → F → Prop)
    (canWitness : P → F → Prop)
    (human god : P)
    (fact : F)
    (hidden : ¬ knows human fact)
    (divineKnowledge : ∀ f, knows god f)
    (witness : ∀ p f, knows p f → canWitness p f) :
    canWitness god fact ∧ ¬ knows human fact := ⟨witness god fact (divineKnowledge fact), hidden⟩

/-- II-II.89.2, co.. An oath serving a necessary settlement can be lawful while a frivolous invocation fails due reverence. -/
theorem a_lawful_use_of_an_oath_does_not_license_its_careless_use
    {A : Type}
    (resolvesNecessaryDispute frivolous lawful : A → Prop)
    (settlement idleOath : A)
    (need : resolvesNecessaryDispute settlement)
    (safeguards : ∀ a, resolvesNecessaryDispute a → lawful a)
    (idle : frivolous idleOath)
    (reverence : ∀ a, frivolous a → ¬ lawful a) :
    lawful settlement ∧ ¬ lawful idleOath := ⟨safeguards settlement need, reverence idleOath idle⟩

/-- II-II.89.3, co.. Right use requires truth, judgment and justice, so the truth of a harmful commitment alone is insufficient. -/
theorem truth_of_an_oath_does_not_make_an_unjust_commitment_good
    {A : Type}
    (truthful justContent goodUse : A → Prop)
    (oath : A)
    (truth : truthful oath)
    (injustice : ¬ justContent oath)
    (requirement : ∀ a, goodUse a → justContent a) :
    ¬ (∀ a, truthful a → goodUse a) := fun h => injustice (requirement oath (h oath truth))

/-- II-II.89.4, co.. The act of appealing to the divine witness manifests reverence through its acknowledgment of superior authority. -/
theorem invoking_divine_testimony_acknowledges_superior_truth
    {A : Type}
    (appealsToGod acknowledgesSuperiorTruth exhibitsReverence : A → Prop)
    (oath : A)
    (invocation : appealsToGod oath)
    (confirmation : ∀ a, appealsToGod a → acknowledgesSuperiorTruth a)
    (honor : ∀ a, acknowledgesSuperiorTruth a → exhibitsReverence a) :
    exhibitsReverence oath := honor oath (confirmation oath invocation)

/-- II-II.89.5, co.. A remedy for want of credibility has an instrumental end, and use beyond its need exceeds its proper measure. -/
theorem the_end_of_an_oath_limits_when_one_should_seek_it
    {A : Type}
    (usedAsRemedy lacksNeed appropriateUse : A → Prop)
    (oath : A)
    (remedial : usedAsRemedy oath)
    (needless : lacksNeed oath)
    (measure : ∀ a, usedAsRemedy a → appropriateUse a → ¬ lacksNeed a) :
    ¬ appropriateUse oath := fun h => measure oath remedial h needless

/-- II-II.89.6, co.. The Gospel serves as the sign in which divine truth is manifest and so can mediate reference to that witness. -/
theorem an_oath_upon_the_gospel_can_refer_to_the_divine_witness
    {S P : Type}
    (manifests invokesThrough : S → P → Prop)
    (principalWitness : P → Prop)
    (gospel : S)
    (god : P)
    (revelation : manifests gospel god)
    (invocation : ∀ s p, manifests s p → invokesThrough s p)
    (witness : principalWitness god) :
    ∃ p, invokesThrough gospel p ∧ principalWitness p := ⟨god, invocation gospel god revelation, witness⟩

/-- II-II.89.7, co.. Aquinas distinguishes the requirement of truth in assertion from an obligation to perform an act under the swearer’s control. -/
theorem a_promissory_oath_concerns_what_the_speaker_can_rightly_perform
    {A : Type}
    (bindsToPerform withinPower justContent : A → Prop)
    (undertaking : A)
    (judicious : ∀ a, bindsToPerform a → withinPower a)
    (just : ∀ a, bindsToPerform a → justContent a)
    (obstacle : ¬ withinPower undertaking ∨ ¬ justContent undertaking) :
    ¬ bindsToPerform undertaking := fun h => obstacle.elim (fun k => k (judicious undertaking h)) (fun k => k (just undertaking h))

/-- II-II.89.8, co.. Aquinas compares a vow and an oath through the inclusion of failures of fidelity among failures of reverence. -/
theorem infidelity_and_irreverence_have_asymmetric_extension
    {A : Type}
    (infidelity irreverence : A → Prop)
    (lesserFailure : A)
    (inclusion : ∀ a, infidelity a → irreverence a)
    (instanceOfIrreverence : irreverence lesserFailure)
    (distinction : ¬ infidelity lesserFailure) :
    (∀ a, infidelity a → irreverence a) ∧ ¬ (∀ a, irreverence a → infidelity a) := ⟨inclusion, fun h => distinction (h lesserFailure instanceOfIrreverence)⟩

/-- II-II.89.9, co.. Aquinas transfers the dispensation argument to a case in which changed circumstances conflict with judgment or justice. -/
theorem a_harmful_particular_case_can_defeat_the_judgment_required_by_an_oath
    {A : Type}
    (harmful soundJudgment enforceable : A → Prop)
    (oath : A)
    (changedCase : harmful oath)
    (judgmentRule : ∀ a, harmful a → ¬ soundJudgment a)
    (requiresJudgment : ∀ a, enforceable a → soundJudgment a) :
    ¬ enforceable oath := fun h => judgmentRule oath changedCase (requiresJudgment oath h)

/-- II-II.89.10, co.. In Aquinas’s historical account a grave spiritual need can warrant an oath from a priest despite the ordinary presumption against requiring one. -/
theorem a_priestly_office_does_not_exclude_every_occasion_for_an_oath
    {P : Type}
    (priest graveSpiritualNeed maySwear : P → Prop)
    (minister : P)
    (office : priest minister)
    (occasion : graveSpiritualNeed minister)
    (exceptionRule : ∀ p, priest p → graveSpiritualNeed p → maySwear p) :
    ¬ (∀ p, priest p → ¬ maySwear p) := fun h => h minister office (exceptionRule minister office occasion)

end Aquinas.OathsAndTestimony
