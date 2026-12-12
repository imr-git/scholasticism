import Scholasticism.Aquinas.SupplementSatisfactionCapacity

namespace Aquinas.Supplement

/-- ST Suppl. 14.1. Independence in contracting a fault (objection 1). -/
theorem separate_occurrence_of_faults_would_allow_separate_pardons_only_if_the_two_kinds_of_independence_agreed
    (E : Type)
    (firstFault furtherFault : E)
    (canOccurWithout canBePardonedWithout : E → E → Prop)
    (independence : canOccurWithout firstFault furtherFault)
    (bridge : ∀ x y, canOccurWithout x y → canBePardonedWithout x y)
    : canBePardonedWithout firstFault furtherFault := bridge firstFault furtherFault independence

/-- ST Suppl. 14.1. The settlement of one among several debts (objection 2). -/
theorem the_payment_of_a_single_debt_yields_the_objection_only_if_divine_mercy_accepts_the_same_kind_of_partial_settlement
    (E : Type)
    (settlement : E)
    (acceptedForOneDebt acceptedForOneOffense : E → Prop)
    (ordinaryPayment : acceptedForOneDebt settlement)
    (comparison : ∀ x, acceptedForOneDebt x → acceptedForOneOffense x)
    : acceptedForOneOffense settlement := comparison settlement ordinaryPayment

/-- ST Suppl. 14.1. A person who restrains one vice (objection 3). -/
theorem restraint_in_one_domain_does_not_establish_reform_in_every_domain
    (E : Type)
    (agent : E)
    (restrainsLust persistsInAvarice : E → Prop)
    (restraint : restrainsLust agent)
    (greed : persistsInAvarice agent)
    : ¬ (∀ x, restrainsLust x → ¬ persistsInAvarice x) := fun h => h agent restraint greed

/-- ST Suppl. 14.1. Isaiah’s contentious fast (contrary argument 1). -/
theorem the_unaccepted_contentious_fast_is_a_counterexample_to_reparation_by_an_external_fast_alone
    (E : Type)
    (contentiousFast : E)
    (fast accepted satisfactory : E → Prop)
    (outwardAct : fast contentiousFast)
    (isaiah : ¬ accepted contentiousFast)
    (condition : ∀ x, satisfactory x → accepted x)
    : ¬ (∀ x, fast x → satisfactory x) := fun h => isaiah (condition contentiousFast (h contentiousFast outwardAct))

/-- ST Suppl. 14.1. A medicine that presupposes grace (contrary argument 2). -/
theorem a_retained_grave_fault_blocks_penitential_healing_through_the_loss_of_grace
    (E : Type)
    (person : E)
    (retainsGrave hasGrace healed : E → Prop)
    (held : retainsGrave person)
    (excludesGrace : ∀ x, retainsGrave x → ¬ hasGrace x)
    (cure : ∀ x, healed x → hasGrace x)
    : ¬ healed person := deliberate_retention_of_a_grave_fault_blocks_reconciliation E person retainsGrave hasGrace healed held excludesGrace cure

/-- ST Suppl. 14.1. The common source of remission (reply 1). -/
theorem remissions_have_a_common_condition_even_when_the_faults_can_be_incurred_separately
    (E F : Type)
    (penitent : E)
    (firstFault furtherFault : F)
    (forgiven : E → F → Prop)
    (restored : E → Prop)
    (shared : ∀ x y, forgiven x y ↔ restored x)
    : forgiven penitent firstFault ↔ forgiven penitent furtherFault := (shared penitent firstFault).trans (shared penitent furtherFault).symm

/-- ST Suppl. 14.1. Two equalities (reply 2). -/
theorem settling_a_debt_while_friendship_remains_broken_fails_the_condition_for_reconciliation_of_an_offense
    (E : Type)
    (payment : E)
    (restoresJustice restoresFriendship reconcilesOffense : E → Prop)
    (settled : restoresJustice payment)
    (obstacle : ¬ restoresFriendship payment)
    (friendshipRequired : ∀ x, reconcilesOffense x → restoresFriendship x)
    : restoresJustice payment ∧ ¬ reconcilesOffense payment := ⟨settled, fun h => obstacle (friendshipRequired payment h)⟩

/-- ST Suppl. 14.1. How one vice draws a person toward another (reply 3). -/
theorem a_retained_vice_that_promotes_another_prevents_complete_removal_of_its_causes
    (E : Type)
    (retainedVice targetVice : E)
    (promotes : E → E → Prop)
    (removed : E → Prop)
    (gregory : promotes retainedVice targetVice)
    (held : ¬ removed retainedVice)
    : ¬ (∀ x, promotes x targetVice → removed x) := fun h => held (h retainedVice gregory)

/-- ST Suppl. 14.2. Daniel’s counsel to Nebuchadnezzar (objection 1). -/
theorem daniels_counsel_would_show_reparation_without_repentance_only_if_its_injunction_were_effective_in_the_unreformed_state
    (E : Type)
    (king : E)
    (unrepentant canSatisfyNow : E → Prop)
    (stateShownByPunishment : unrepentant king)
    (proposedReading : canSatisfyNow king)
    : ¬ (∀ x, unrepentant x → ¬ canSatisfyNow x) := fun h => h king stateShownByPunishment proposedReading

/-- ST Suppl. 14.2. Certainty concerning one’s condition (objection 2). -/
theorem uncertainty_about_charity_would_extend_to_satisfaction_if_the_knower_sees_the_condition
    (E : Type)
    (person : E)
    (certainOfSatisfaction certainOfCharity : E → Prop)
    (ecclesiastes : ¬ certainOfCharity person)
    (knownCondition : ∀ x, certainOfSatisfaction x → certainOfCharity x)
    : ¬ certainOfSatisfaction person := fun h => ecclesiastes (knownCondition person h)

/-- ST Suppl. 14.2. Intention at the beginning of an act (objection 3). -/
theorem an_initial_charitable_intention_reaches_a_later_work_only_with_a_continuity_premise
    (E : Type)
    (initial laterWork : E)
    (formedByCharity continuesIn : E → Prop)
    (beginning : formedByCharity initial)
    (continuous : continuesIn laterWork)
    (propagation : ∀ x y, formedByCharity x → continuesIn y → formedByCharity y)
    : formedByCharity laterWork := propagation initial laterWork beginning continuous

/-- ST Suppl. 14.2. A matching external measure (objection 4). -/
theorem matching_the_quantity_of_a_penalty_can_coexist_with_absence_of_charity
    (E : Type)
    (work : E)
    (matchesQuantity formedByCharity : E → Prop)
    (measure : matchesQuantity work)
    (unformed : ¬ formedByCharity work)
    : ¬ (∀ x, matchesQuantity x → formedByCharity x) := fun h => unformed (h work measure)

/-- ST Suppl. 14.2. Charity covers offenses (contrary argument 1). -/
theorem charitys_role_in_covering_faults_excludes_works_outside_charity_under_the_contrarys_causal_reading
    (E : Type)
    (work : E)
    (satisfactory coversFault formedByCharity : E → Prop)
    (reparative : ∀ x, satisfactory x → coversFault x)
    (proverbsReading : ∀ x, coversFault x → formedByCharity x)
    (unformed : ¬ formedByCharity work)
    : ¬ satisfactory work := satisfactory_work_requires_the_charity_that_makes_it_acceptable E work satisfactory coversFault formedByCharity reparative proverbsReading unformed

/-- ST Suppl. 14.2. The distribution of one’s goods (contrary argument 2). -/
theorem pauls_example_of_alms_excludes_satisfactory_efficacy_from_an_outward_work_alone
    (E : Type)
    (gift : E)
    (alms unformed profits : E → Prop)
    (distribution : alms gift)
    (loveless : unformed gift)
    (paul : ∀ x, alms x → unformed x → ¬ profits x)
    : ∃ x, alms x ∧ ¬ profits x := ⟨gift, distribution, paul gift distribution loveless⟩

/-- ST Suppl. 14.2. The order of Daniel’s counsel (reply 1). -/
theorem a_sequence_of_repentance_and_almsgiving_does_not_place_the_reparative_work_before_repentance
    (repentance alms : Nat)
    (orderOfCounsel : repentance < alms)
    : ¬ alms ≤ repentance := Nat.not_le_of_gt orderOfCounsel

/-- ST Suppl. 14.2. Uncertainty and the obligation to repeat (reply 2). -/
theorem absence_of_certainty_does_not_impose_repetition_where_the_work_was_done_without_conscious_mortal_fault
    (E : Type)
    (person : E)
    (externallyComplete consciousMortal certainOfFullReparation mustRepeat : E → Prop)
    (performed : externallyComplete person)
    (conscience : ¬ consciousMortal person)
    (fear : ¬ certainOfFullReparation person)
    (practice : ∀ x, externallyComplete x → ¬ consciousMortal x → ¬ mustRepeat x)
    : ¬ certainOfFullReparation person ∧ ¬ mustRepeat person := ⟨fear, practice person performed conscience⟩

/-- ST Suppl. 14.2. The interruption of an intention (reply 3). -/
theorem a_subsequent_interruption_blocks_the_initial_intentions_influence_on_the_later_work
    (E : Type)
    (laterWork : E)
    (occursAfterBreak derivesForceFromBeginning : E → Prop)
    (sinIntervened : occursAfterBreak laterWork)
    (continuity : ∀ x, derivesForceFromBeginning x → ¬ occursAfterBreak x)
    : ¬ derivesForceFromBeginning laterWork := fun h => continuity laterWork h sinIntervened

/-- ST Suppl. 14.2. Testing both standards of adequacy (reply 4). -/
theorem neither_absolute_equivalence_nor_divine_acceptance_is_available_for_the_specific_unformed_work
    (E : Type)
    (work : E)
    (equivalent acceptable sufficient : E → Prop)
    (finite : ¬ equivalent work)
    (unaccepted : ¬ acceptable work)
    (proposedStandards : ∀ x, sufficient x → equivalent x ∨ acceptable x)
    : ¬ sufficient work := fun h => (proposedStandards work h).elim finite unaccepted

end Aquinas.Supplement
