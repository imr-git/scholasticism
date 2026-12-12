import Scholasticism.Aquinas.HonorAndService

namespace Aquinas.ObedienceAndCommand

/-- II-II.104.1, co.. The author treats a command as the rational act by which a superior directs those under the relevant authority. -/
theorem a_command_from_authority_has_a_claim_within_its_order
    {A : Type}
    (dulyAuthorized directsUnderAuthority owedCompliance : A → Prop)
    (command : A)
    (authorization : dulyAuthorized command)
    (governance : ∀ a, dulyAuthorized a → directsUnderAuthority a)
    (order : ∀ a, directsUnderAuthority a → owedCompliance a) :
    owedCompliance command := order command (governance command authorization)

/-- II-II.104.2, co.. Aquinas includes the known will of a superior among the objects of obedience even before an express command. -/
theorem obedience_can_respond_to_a_tacit_but_known_command
    {A : Type}
    (knownWill measuresObedience verballyStated : A → Prop)
    (tacit : A)
    (understood : knownWill tacit)
    (command : ∀ a, knownWill a → measuresObedience a)
    (silence : ¬ verballyStated tacit) :
    ∃ a, measuresObedience a ∧ ¬ verballyStated a := ⟨tacit, command tacit understood, silence⟩

/-- II-II.104.3, co.. The comparison between theological virtue and obedience turns on the priority of the end over the surrender made for it. -/
theorem the_end_of_adherence_to_god_orders_renunciation_of_created_goods
    {A : Type}
    (orderedFor higherAsEnd : A → A → Prop)
    (surrender adherence : A)
    (orientation : orderedFor surrender adherence)
    (priority : ∀ a c, orderedFor a c → higherAsEnd c a) :
    higherAsEnd adherence surrender := priority surrender adherence orientation

/-- II-II.104.4, co.. Aquinas moves from God as first mover of every will to an obligation of justice toward the divine command. -/
theorem universal_divine_motion_of_wills_grounds_a_universal_debt_in_the_article
    {P : Type}
    (hasWill movedByFirstPrinciple owesDivineObedience : P → Prop)
    (firstMover : ∀ p, hasWill p → movedByFirstPrinciple p)
    (justice : ∀ p, movedByFirstPrinciple p → owesDivineObedience p) :
    ∀ p, hasWill p → owesDivineObedience p := fun p h => justice p (firstMover p h)

/-- II-II.104.5, co.. Aquinas distinguishes an order outside jurisdiction from an order overridden by a higher competent authority. -/
theorem a_human_command_can_fail_through_scope_or_a_higher_command
    {A : Type}
    (binding withinScope contraryToHigher : A → Prop)
    (command : A)
    (scopeRule : ∀ a, binding a → withinScope a)
    (priority : ∀ a, binding a → ¬ contraryToHigher a)
    (defect : ¬ withinScope command ∨ contraryToHigher command) :
    ¬ binding command := fun h => defect.elim (fun k => k (scopeRule command h)) (fun k => priority command h k)

/-- II-II.104.6, co.. Aquinas argues from faith’s strengthening of justice to the continuance of a civil obligation within its proper order. -/
theorem christian_faith_preserves_a_duly_constituted_civil_debt
    {P : Type}
    (faithful preservesJustice civilDebtValid : P → Prop)
    (believer : P)
    (faith : faithful believer)
    (justice : ∀ p, faithful p → preservesJustice p)
    (civic : ∀ p, preservesJustice p → civilDebtValid p) :
    civilDebtValid believer := civic believer (justice believer faith)

end Aquinas.ObedienceAndCommand
