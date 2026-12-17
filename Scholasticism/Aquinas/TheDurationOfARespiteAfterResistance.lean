import Scholasticism.Lombard.AngelicCreation
import Scholasticism.Aquinas.TheRealityOfASignAndTheSourceOfItsAuthority

namespace Aquinas.Prima

/-- ST I. 114.5, arg. 1 The later attack alleged in the objection. -/
theorem a_later_attack_in_the_passion_refutes_a_permanent_prohibition_but_does_not_measure_the_intervening_rest
    (Time : Type)
    (desert passion rest : Time)
    (attacks : Time → Prop)
    (later : attacks passion)
    (interval : ¬ attacks rest)
    (different : desert ≠ passion)
    : (desert ≠ passion ∧ attacks passion ∧ passion ≠ rest) ∧ ¬ (∀ t, ¬ attacks t) ∧ ¬ (∀ t, attacks t) := by
  exact ⟨⟨different,later,fun e => interval (e ▸ later)⟩,fun never => never _ later,fun always => interval (always _)⟩

/-- ST I. 114.5, arg. 2 The objection from the effect of a penalty. -/
theorem a_stronger_desire_to_renew_an_attack_does_not_grant_the_permission_needed_to_renew_it
    (Time : Type)
    (earlier relief : Time)
    (eagerness : Time → Nat)
    (permitted attacks : Time → Prop)
    (provoked : eagerness earlier < eagerness relief)
    (respite : ¬ permitted relief)
    (limit : ∀ t, attacks t → permitted t)
    : (eagerness earlier < eagerness relief ∧ ¬ attacks relief) ∧ ¬ (∀ t, eagerness earlier < eagerness t → attacks t) := by
  have n := fun h => respite (limit _ h)
  exact ⟨⟨provoked,n⟩,fun rule => n (rule _ provoked)⟩

/-- ST I. 114.5, s. c. Matthew’s account of departure. -/
theorem matthews_departure_supplies_a_time_with_no_continued_attack_without_fixing_the_length_of_the_interval
    (Time : Type)
    (contest departure : Time)
    (contests left : Time → Prop)
    (temptation : contests contest)
    (matthew : left departure)
    (means : ∀ t, left t → ¬ contests t)
    : (contests contest ∧ ¬ contests departure ∧ contest ≠ departure) ∧ ¬ (∀ t, contests t) := by
  have n := means _ matthew
  exact ⟨⟨temptation,n,fun e => n (e ▸ temptation)⟩,fun h => n (h _)⟩

/-- ST I. 114.5, co. Lombard’s alternatives and Aquinas’s qualification. -/
theorem a_restriction_indexed_by_the_vice_and_a_restriction_indexed_by_the_person_and_the_interval_have_different_consequences
    (Trial Person Vice : Type)
    (episode : Trial)
    (first : Person)
    (pride : Vice)
    (victim : Trial → Person)
    (vice : Trial → Vice)
    (during permitted attacks : Trial → Prop)
    (change : victim episode = first ∧ vice episode ≠ pride ∧ during episode)
    (mercy : ∀ e, victim e = first ∧ during e → ¬ permitted e)
    (authority : ∀ e, attacks e → permitted e)
    : (victim episode = first ∧ during episode ∧ ¬ attacks episode) ∧ ¬ (vice episode = pride) ∧ (∃ e, victim e = first ∧ during e ∧ vice e ≠ pride) := by
  have law := Lombard.defeated_tempter_lacks_a_further_attempt_conditionally (fun e => victim e = first ∧ during e) permitted attacks mercy authority
  exact ⟨⟨change.1,change.2.2,law _ ⟨change.1,change.2.2⟩⟩,change.2.1,⟨episode,change.1,change.2.2,change.2.1⟩⟩

/-- ST I. 114.5, co. The external limit and the agent’s own strategy. -/
theorem the_case_of_the_man_who_is_left_and_later_revisited_permits_a_real_respite_under_either_account_of_its_cause
    (Time : Type)
    (rest returnTime : Time)
    (attacks permitted willing : Time → Prop)
    (conditions : ∀ t, attacks t → permitted t ∧ willing t)
    (grounds : ¬ permitted rest ∨ ¬ willing rest)
    (renewal : attacks returnTime)
    : (¬ attacks rest ∧ attacks returnTime ∧ rest ≠ returnTime) ∧ (permitted returnTime ∧ willing returnTime) ∧ ¬ (∀ t, ¬ attacks t) := by
  have n : ¬ attacks rest := fun h => grounds.elim (fun p => p (conditions _ h).1) (fun w => w (conditions _ h).2)
  have later := a_temporary_withdrawal_does_not_rule_out_a_later_return Time rest returnTime attacks n renewal
  exact ⟨⟨n,renewal,later.1⟩,conditions _ renewal,later.2⟩

/-- ST I. 114.5, ad arg. Answering both objections together. -/
theorem a_respite_protects_the_person_in_the_interval_even_when_the_agent_remains_hostile_and_returns_afterwards
    (Time : Type)
    (respite later : Time)
    (canPress envies presses : Time → Prop)
    (protects : ¬ canPress respite)
    (animus : envies respite)
    (power : ∀ t, presses t → canPress t)
    (returns : presses later)
    : (envies respite ∧ ¬ presses respite) ∧ (canPress later ∧ presses later) ∧ respite ≠ later := by
  have n := fun p => protects (power _ p)
  exact ⟨⟨animus,n⟩,⟨power _ returns,returns⟩,fun e => n (e ▸ returns)⟩

end Aquinas.Prima
