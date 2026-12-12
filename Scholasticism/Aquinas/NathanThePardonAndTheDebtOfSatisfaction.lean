import Scholasticism.Aquinas.TheEndRetainedAndTheLimitOfPenalDebt

namespace Aquinas.NathanThePardonAndTheDebtOfSatisfaction

/-- I-II.87.6, arg. 1. The objection transfers removal of the cause to removal of the effect. It applies directly only with concurrent dependence on the original act. -/
theorem cessation_of_the_act_removes_every_debt_only_if_the_debt_requires_the_act_to_be_underway
    {T : Type}
    (later : T)
    (acting liable : T → Prop)
    (stopped : ¬ acting later)
    (currentCause : ∀ t, liable t → acting t) :
    ¬ liable later := fun h => stopped (currentCause _ h)

/-- I-II.87.6, ad 1. In the first state the stain can still ground a debt. In the second its removal eliminates that description while repair remains due. -/
theorem the_debt_remaining_after_cessation_of_the_act_and_the_satisfaction_remaining_after_remission_need_not_have_the_same_description
    {S : Type}
    (ceased reconciled : S)
    (stain debtFromStain satisfaction : S → Prop)
    (first : stain ceased)
    (liability : ∀ s, stain s → debtFromStain s)
    (laterState : ¬ stain reconciled)
    (sameReason : ∀ s, debtFromStain s → stain s)
    (compensation : satisfaction reconciled) :
    (debtFromStain ceased ∧ satisfaction reconciled ∧ ¬ debtFromStain reconciled) ∧ ceased ≠ reconciled := by
  have n := fun (d : debtFromStain reconciled) => laterState (sameReason _ d)
  exact ⟨⟨liability _ first,compensation,n⟩,fun eq => laterState (eq ▸ first)⟩

/-- I-II.87.6, arg. 2. The objection associates virtue with reward and treats every claim for satisfaction as a punitive verdict against present vice. -/
theorem the_return_to_virtue_excludes_any_residual_debt_only_when_all_debt_is_classified_as_punishment_without_qualification
    {P : Type}
    (penitent : P)
    (virtuous penalStrict debt : P → Prop)
    (recovery : virtuous penitent)
    (present : ∀ p, virtuous p → ¬ penalStrict p)
    (broad : ∀ p, debt p → penalStrict p) :
    ¬ debt penitent := fun h => present _ recovery (broad _ h)

/-- I-II.87.6, ad 2. Returning to right conduct can include the duty to make reparation to God or neighbor. This is compatible with freedom from strict punishment for present disorder. -/
theorem a_virtuous_agent_can_owe_reparation_precisely_because_virtue_disposes_the_agent_to_make_good_an_earlier_wrong
    {P : Type}
    (reconciled : P)
    (virtuous injuredNeighbor mustRepair penalStrict : P → Prop)
    (virtue : virtuous reconciled)
    (injury : injuredNeighbor reconciled)
    (just : ∀ p, virtuous p → injuredNeighbor p → mustRepair p)
    (restored : ∀ p, virtuous p → ¬ penalStrict p) :
    (mustRepair reconciled ∧ ¬ penalStrict reconciled) ∧ ¬ (∀ p, mustRepair p → penalStrict p) := by
  have r := just _ virtue injury
  have n := restored _ virtue
  exact ⟨⟨r,n⟩,fun all => n (all _ r)⟩

/-- I-II.87.6, arg. 3. The medical objection presupposes that removing guilt heals everything to which a remedy could be addressed. -/
theorem complete_healing_of_the_only_illness_being_treated_would_end_the_reason_for_the_medicine
    {P : Type}
    (recovered : P)
    (sound needsRemedy : P → Prop)
    (healed : sound recovered)
    (noDisease : ∀ p, sound p → ¬ needsRemedy p) :
    ¬ needsRemedy recovered := noDisease _ healed

/-- I-II.87.6, ad 3. Aquinas names three matters that may remain even when the original deformity of the will has been removed. The example of David illustrates the importance of the witnesses. -/
theorem healing_the_will_can_leave_three_distinct_objects_for_reparation_other_powers_the_order_of_justice_and_the_witnesses_scandal
    {P : Type}
    (penitent : P)
    (healed otherPower debt scandal train restore edify : P → Prop)
    (will : healed penitent)
    (residual : otherPower penitent ∧ debt penitent ∧ scandal penitent)
    (habits : ∀ p, otherPower p → train p)
    (equality : ∀ p, debt p → restore p)
    (others : ∀ p, scandal p → edify p) :
    healed penitent ∧ train penitent ∧ restore penitent ∧ edify penitent := ⟨will,habits _ residual.1,equality _ residual.2.1,others _ residual.2.2⟩

/-- I-II.87.6, s. c.. In 2 Samuel 12:13–14, pardon and the assurance of survival refer to David. The following sentence names his son. The proof also excludes inferring that the child committed the father’s deed. -/
theorem nathans_assurance_to_david_and_the_subsequent_loss_distinguish_the_person_pardoned_from_the_child_who_dies
    {P : Type}
    (David child : P)
    (pardoned spared dies committed : P → Prop)
    (oracle : pardoned David ∧ spared David)
    (afterward : dies child)
    (difference : ∀ p, spared p → ¬ dies p)
    (deed : committed David)
    (own : ¬ committed child) :
    (pardoned David ∧ committed David ∧ dies child ∧ David ≠ child) ∧ ¬ (∀ p, dies p → committed p) := by
  have n := difference _ oracle.2
  exact ⟨⟨oracle.1,deed,afterward,fun eq => n (eq.symm ▸ afterward)⟩,fun all => own (all _ afterward)⟩

/-- I-II.87.6, co.. A penitent may voluntarily undertake a burden taken by itself as unwelcome. The restoration of the will changes the reason under which the remaining burden is due. -/
theorem forgiven_guilt_and_accepted_reparation_can_coexist_when_the_burden_is_chosen_for_the_sake_of_restoring_justice
    {P : Type}
    (penitent : P)
    (reconciled guilty repairDue satisfaction burden voluntary : P → Prop)
    (restored : reconciled penitent)
    (remission : ∀ p, reconciled p → ¬ guilty p)
    (imbalance : repairDue penitent)
    (recompense : ∀ p, repairDue p → satisfaction p)
    (cost : burden penitent)
    (choice : ∀ p, reconciled p → satisfaction p → voluntary p) :
    (¬ guilty penitent ∧ satisfaction penitent) ∧ (burden penitent ∧ voluntary penitent) ∧ ¬ (∀ p, satisfaction p → guilty p) := by
  have h := Aquinas.MoralPenalDebt.forgiveness_can_leave_a_debt_of_satisfaction reconciled guilty repairDue satisfaction penitent restored remission imbalance recompense
  exact ⟨h,⟨cost,choice _ restored h.2⟩,fun all => h.1 (all _ h.2)⟩

end Aquinas.NathanThePardonAndTheDebtOfSatisfaction
