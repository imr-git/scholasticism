import Scholasticism.Aquinas.TheImpedimentToDigestionAndTheScopeOfAUniversalCause

namespace Aquinas.Prima

/-- ST I. 103.8, arg. 1 Isaiah’s accusation. -/
theorem isaiahs_accusation_identifies_disobedient_speech_and_deeds_without_making_resistance_to_a_due_good_the_destruction_of_all_order
    (Act : Type)
    (speech deed : Act)
    (againstDue withinOrder : Act → Prop)
    (accusation : againstDue speech ∧ againstDue deed)
    (existence : withinOrder speech ∧ withinOrder deed)
    : (∃ a, againstDue a ∧ withinOrder a) ∧ ¬ (∀ a, againstDue a → ¬ withinOrder a) := by
  exact ⟨⟨speech,accusation.1,existence.1⟩,fun h => h _ accusation.2 existence.2⟩

/-- ST I. 103.8, arg. 2 What just punishment presupposes. -/
theorem a_just_penalty_entails_a_breach_of_a_requirement_only_under_the_principle_that_punishment_without_such_a_breach_is_unjust
    (Person Rule : Type)
    (offender : Person)
    (punished : Person → Prop)
    (breached : Person → Rule → Prop)
    (penalty : punished offender)
    (justice : ∀ p, (¬ (∃ r, breached p r)) → ¬ punished p)
    : ∃ r, breached offender r := by
  classical
  by_contra no
  exact justice _ no penalty

/-- ST I. 103.8, arg. 3 The thing opposed is itself governed. -/
theorem one_governed_agent_opposing_another_gives_a_conflict_among_subjects_without_yielding_an_agent_outside_the_whole
    (Being : Type)
    (one other : Being)
    (fights : Being → Being → Prop)
    (governed : Being → Prop)
    (battle : fights one other)
    (scope : ∀ p, governed p)
    : (∃ p q, governed p ∧ governed q ∧ fights p q) ∧ ¬ (∀ p q, fights p q → ¬ governed p) := by
  exact ⟨⟨one,other,scope _,scope _,battle⟩,fun h => h _ _ battle (scope _)⟩

/-- ST I. 103.8, s. c. The dialogue’s two questions. -/
theorem boethiuss_two_steps_exclude_both_willing_to_resist_the_universal_good_and_an_effective_power_to_overcome_it
    (Agent : Type)
    (sufficiency : Nat)
    (availablePower : Agent → Nat)
    (seeksGood willsOpposition effectiveOpponent : Agent → Prop)
    (appetite : ∀ a, seeksGood a)
    (willing : ∀ a, seeksGood a → ¬ willsOpposition a)
    (capacityBound : ∀ a, availablePower a ≤ sufficiency)
    (prevail : ∀ a, effectiveOpponent a → sufficiency < availablePower a)
    : (∀ a, ¬ willsOpposition a) ∧ ¬ (∃ a, effectiveOpponent a) := by
  exact ⟨fun a => willing _ (appetite _),fun ⟨a,e⟩ => (Nat.not_lt_of_ge (capacityBound _)) (prevail _ e)⟩

/-- ST I. 103.8, co. The good under which one acts. -/
theorem a_deliberately_wrong_act_can_seek_a_particular_apparent_good_and_thereby_presuppose_the_order_to_good
    (Act : Type)
    (deed : Act)
    (chosen seeksGood withinOrder missesDue : Act → Prop)
    (will : chosen deed)
    (appetite : ∀ a, chosen a → seeksGood a)
    (reach : ∀ a, seeksGood a → withinOrder a)
    (wrong : missesDue deed)
    : (seeksGood deed ∧ withinOrder deed ∧ missesDue deed) ∧ ¬ (∀ a, missesDue a → ¬ withinOrder a) := by
  have h := voluntary_pursuit_of_a_good_presupposes_the_universal_order Act deed chosen seeksGood withinOrder will appetite reach
  exact ⟨⟨appetite _ will,h,wrong⟩,fun all => all _ wrong h⟩

/-- ST I. 103.8, co. Why wisdom disposes sweetly. -/
theorem one_first_source_can_impress_different_inclinations_while_natural_and_voluntary_agents_act_through_their_own_respective_principles
    (Being Mode : Type)
    (naturalAgent chooser : Being)
    (nature will : Mode)
    (modeOf : Being → Mode)
    (impressed : Mode → Prop)
    (movesThrough : Being → Mode → Prop)
    (kinds : modeOf naturalAgent = nature ∧ modeOf chooser = will)
    (two : nature ≠ will)
    (source : ∀ p, impressed (modeOf p))
    (activity : ∀ p, movesThrough p (modeOf p))
    : (impressed nature ∧ impressed will) ∧ (movesThrough naturalAgent nature ∧ movesThrough chooser will) ∧ naturalAgent ≠ chooser := by
  have d : naturalAgent ≠ chooser := fun e => two (kinds.1.symm.trans ((congrArg modeOf e).trans kinds.2))
  exact ⟨⟨kinds.1 ▸ source _,kinds.2 ▸ source _⟩,⟨kinds.1 ▸ activity _,kinds.2 ▸ activity _⟩,d⟩

/-- ST I. 103.8, ad 1 The norm violated by a sinner. -/
theorem the_good_which_makes_an_offense_choiceworthy_to_the_offender_can_differ_from_the_good_due_under_the_offenders_status
    (Good : Type)
    (apparent due : Good)
    (pursued appropriate violated : Good → Prop)
    (punishable : Prop)
    (intent : pursued apparent)
    (missed : appropriate due ∧ violated due)
    (defect : ∀ g, violated g → ¬ pursued g)
    (justice : ∀ g, appropriate g → violated g → punishable)
    : (pursued apparent ∧ appropriate due ∧ punishable) ∧ apparent ≠ due := by
  exact ⟨⟨intent,missed.1,justice _ missed.1 missed.2⟩,fun e => defect _ missed.2 (e ▸ intent)⟩

/-- ST I. 103.8, ad 3 Resistance to a particular execution. -/
theorem opposition_to_one_particular_cause_requires_a_further_transfer_to_become_opposition_to_the_universal_cause
    (Event Cause : Type)
    (struggle : Event)
    (impeded other : Cause)
    (inCause : Event → Cause → Prop)
    (whole : Event → Prop)
    (failure : ¬ inCause struggle impeded)
    (otherCause : inCause struggle other)
    (subsumed : ∀ e c, inCause e c → whole e)
    : (¬ inCause struggle impeded ∧ whole struggle) ∧ ¬ (∀ e, ¬ inCause e impeded → ¬ whole e) := by
  have h := an_event_outside_one_particular_order_can_remain_in_universal_order Event Cause struggle impeded other inCause whole failure otherCause subsumed
  exact ⟨h,fun all => all _ h.1 h.2⟩

end Aquinas.Prima
