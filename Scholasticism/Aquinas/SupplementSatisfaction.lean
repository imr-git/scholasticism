import Scholasticism.Aquinas.SupplementConfession

namespace Aquinas.Supplement

/-- ST Suppl. 11.1. The seal as an outward sign. -/
theorem keeping_a_confidence_signifies_the_covering_of_forgiven_fault
    (E : Type)
    (act : E)
    (sacramental manifestsCovering keepsHidden disclosesFault : E → Prop)
    (rite : sacramental act)
    (sign : ∀ x, sacramental x → manifestsCovering x)
    (expression : ∀ x, manifestsCovering x → keepsHidden x)
    (breach : ∀ x, keepsHidden x → ¬ disclosesFault x)
    : ¬ disclosesFault act := breach act (expression act (sign act rite))

/-- ST Suppl. 11.2. Direct and indirect objects of the seal. -/
theorem indirect_disclosure_can_identify_a_penitent_or_fault
    (E : Type)
    (circumstance : E)
    (revealsFault identifiesPenitent coveredIndirectly : E → Prop)
    (identification : identifiesPenitent circumstance)
    (linkage : ∀ x, identifiesPenitent x → coveredIndirectly x)
    (secondary : ¬ revealsFault circumstance)
    : coveredIndirectly circumstance ∧ ¬ revealsFault circumstance := ⟨linkage circumstance identification, secondary⟩

/-- ST Suppl. 11.3. A participant’s duty to keep silence. -/
theorem participating_in_the_hearing_can_impose_a_duty_without_priestly_office
    (E : Type)
    (listener : E)
    (heardInNecessity owesSilence priest strictlyHoldsSeal : E → Prop)
    (participation : heardInNecessity listener)
    (duty : ∀ x, heardInNecessity x → owesSilence x)
    (lay : ¬ priest listener)
    (proper : ∀ x, strictlyHoldsSeal x → priest x)
    : owesSilence listener ∧ ¬ strictlyHoldsSeal listener := ⟨duty listener participation, fun h => lay (proper listener h)⟩

/-- ST Suppl. 11.4. Permission and the separate consideration of scandal. -/
theorem the_medieval_permission_case_retains_an_independent_reason_for_silence
    (E : Type)
    (report : E)
    (permittedUnderNewTitle scandalRisk reasonForSilence : E → Prop)
    (license : permittedUnderNewTitle report)
    (danger : scandalRisk report)
    (scandal : ∀ x, scandalRisk x → reasonForSilence x)
    : permittedUnderNewTitle report ∧ reasonForSilence report := ⟨license, scandal report danger⟩

/-- ST Suppl. 11.5. One matter known under two titles. -/
theorem having_independent_evidence_does_not_erase_the_confessional_source
    (E F : Type)
    (observation confession : E)
    (event : F)
    (supports : E → F → Prop)
    (sealed : E → Prop)
    (seen : supports observation event)
    (heard : supports confession event)
    (privateBasis : ¬ sealed observation)
    (sealApplies : sealed confession)
    : supports observation event ∧ supports confession event ∧ observation ≠ confession := ⟨seen, heard, fun h => privateBasis (h.symm ▸ sealApplies)⟩

/-- ST Suppl. 12.1. Satisfaction as an act of virtue. -/
theorem proportionate_recompense_has_the_formal_character_of_a_virtuous_mean
    (E : Type)
    (satisfaction : E)
    (proportionate exhibitsMean virtuousInForm : E → Prop)
    (measure : proportionate satisfaction)
    (equality : ∀ x, proportionate x → exhibitsMean x)
    (formal : ∀ x, exhibitsMean x → virtuousInForm x)
    : virtuousInForm satisfaction := formal satisfaction (equality satisfaction measure)

/-- ST Suppl. 12.2. The relevant part of justice. -/
theorem self_imposed_recompense_for_a_prior_offense_belongs_to_penitential_justice
    (E : Type)
    (act : E)
    (restoresEquality assumedByOffender responseToOffense justice penitential : E → Prop)
    (recompense : restoresEquality act)
    (returnToOrder : ∀ x, restoresEquality x → justice x)
    (voluntary : assumedByOffender act)
    (past : responseToOffense act)
    (special : ∀ x, justice x → assumedByOffender x → responseToOffense x → penitential x)
    : justice act ∧ penitential act := by
  have j := returnToOrder act recompense
  exact ⟨j, special act j voluntary past⟩

/-- ST Suppl. 12.3. Repair of fault and prevention of its recurrence. -/
theorem removing_an_occasion_does_not_make_free_resistance_superfluous
    (E : Type)
    (situation : E)
    (occasionRemoved freeWillYields relapse : E → Prop)
    (removal : occasionRemoved situation)
    (yielding : freeWillYields situation)
    (returnToFault : ∀ s, freeWillYields s → relapse s)
    : occasionRemoved situation ∧ relapse situation := ⟨removal, returnToFault situation yielding⟩

/-- ST Suppl. 13.1. Two measures of equality. -/
theorem proportional_satisfaction_need_not_equal_the_gift_in_absolute_quantity
    (E : Type)
    (response : E)
    (returnsWhatOneCan acceptedInProportion exactEquivalence : E → Prop)
    (capacity : returnsWhatOneCan response)
    (proportion : ∀ x, returnsWhatOneCan x → acceptedInProportion x)
    (disparity : ¬ exactEquivalence response)
    : acceptedInProportion response ∧ ¬ exactEquivalence response := ⟨proportion response capacity, disparity⟩

/-- ST Suppl. 13.2. Satisfaction undertaken for another. -/
theorem paying_anothers_debt_does_not_transfer_the_medicinal_effect
    (E F : Type)
    (penitent helper : E)
    (payment : F)
    (pays : E → F → Prop)
    (dischargesDebtOf : F → E → Prop)
    (personallyUndergoes receivesExerciseBenefit : E → F → Prop)
    (substitute : pays helper payment)
    (credit : ∀ p, pays p payment → dischargesDebtOf payment penitent)
    (absent : ¬ personallyUndergoes penitent payment)
    (treatment : ∀ p a, receivesExerciseBenefit p a → personallyUndergoes p a)
    : dischargesDebtOf payment penitent ∧ ¬ receivesExerciseBenefit penitent payment := ⟨credit helper substitute, fun h => absent (treatment penitent payment h)⟩

/-- ST Suppl. 14.1. Satisfaction and the restoration of friendship. -/
theorem deliberate_retention_of_a_grave_fault_blocks_reconciliation
    (E : Type)
    (penitent : E)
    (retaining reconciled satisfies : E → Prop)
    (held : retaining penitent)
    (obstruction : ∀ x, retaining x → ¬ reconciled x)
    (friendship : ∀ x, satisfies x → reconciled x)
    : ¬ satisfies penitent := fun h => obstruction penitent held (friendship penitent h)

/-- ST Suppl. 14.2. The work’s acceptability after remission. -/
theorem satisfactory_work_requires_the_charity_that_makes_it_acceptable
    (E : Type)
    (work : E)
    (satisfactory accepted formedByCharity : E → Prop)
    (reparation : ∀ w, satisfactory w → accepted w)
    (grace : ∀ w, accepted w → formedByCharity w)
    (unformed : ¬ formedByCharity work)
    : ¬ satisfactory work := fun h => unformed (grace work (reparation work h))

/-- ST Suppl. 14.3. Can a dead work later be made satisfactory?. -/
theorem later_charity_does_not_change_the_origin_of_a_completed_work
    (E : Type)
    (work : E)
    (acceptableWhenDone laterSatisfactory laterCharity : E → Prop)
    (past : ¬ acceptableWhenDone work)
    (later : laterCharity work)
    (acceptance : ∀ w, laterSatisfactory w → acceptableWhenDone w)
    : laterCharity work ∧ ¬ laterSatisfactory work := ⟨later, fun h => past (acceptance work h)⟩

/-- ST Suppl. 14.4. Goods obtainable without charity. -/
theorem a_habit_of_good_acts_can_grow_without_strict_merit
    (E : Type)
    (act : E)
    (habituates meritorious : E → Prop)
    (formedByCharity : E → Prop)
    (disposition : habituates act)
    (unformed : ¬ formedByCharity act)
    (strict : ∀ x, meritorious x → formedByCharity x)
    : habituates act ∧ ¬ meritorious act := ⟨disposition, fun h => unformed (strict act h)⟩

/-- ST Suppl. 14.5. Two senses of a smaller penalty. -/
theorem avoiding_new_debt_is_distinct_from_remitting_debt_already_incurred
    (E : Type)
    (act : E)
    (avertsOmission lessensExistingDebt removesFault : E → Prop)
    (preventive : avertsOmission act)
    (limit : ¬ removesFault act)
    (due : ∀ x, lessensExistingDebt x → removesFault x)
    : avertsOmission act ∧ ¬ lessensExistingDebt act := ⟨preventive, fun h => limit (due act h)⟩

/-- ST Suppl. 15.1. Good and penal work. -/
theorem satisfactory_work_must_both_honor_god_and_cost_the_offender
    (E : Type)
    (act : E)
    (satisfactory honors givesSomethingUp good penal : E → Prop)
    (reparation : satisfactory act)
    (endNature : ∀ x, satisfactory x → honors x ∧ givesSomethingUp x)
    (honor : ∀ x, honors x → good x)
    (loss : ∀ x, givesSomethingUp x → penal x)
    : good act ∧ penal act := ⟨honor act (endNature act reparation).1, loss act (endNature act reparation).2⟩

/-- ST Suppl. 15.2. An imposed affliction and its acceptance. -/
theorem a_patiently_accepted_affliction_can_become_the_sufferers_own_act
    (E : Type)
    (trial : E)
    (acceptedForPurification voluntaryRecompense satisfactory : E → Prop)
    (patience : acceptedForPurification trial)
    (appropriation : ∀ e, acceptedForPurification e → voluntaryRecompense e)
    (satisfaction : ∀ e, voluntaryRecompense e → satisfactory e)
    : satisfactory trial := satisfaction trial (appropriation trial patience)

/-- ST Suppl. 15.3. Almsgiving, fasting and prayer. -/
theorem three_forms_of_satisfaction_correspond_to_three_kinds_of_goods
    (E F : Type)
    (alms fast prayer : E)
    (external bodily spiritual : F)
    (addresses : E → F)
    (covers : F → Prop)
    (goods : addresses alms = external ∧ addresses fast = bodily ∧ addresses prayer = spiritual)
    (practice : ∀ x, covers (addresses x))
    : covers external ∧ covers bodily ∧ covers spiritual := by
  obtain ⟨h1, h2, h3⟩ := goods
  exact ⟨h1 ▸ practice alms, h2 ▸ practice fast, h3 ▸ practice prayer⟩

/-- ST Suppl. 16.1. Habit without available matter. -/
theorem an_innocent_subject_can_have_penitential_habit_without_an_act_of_penance
    (E : Type)
    (innocent : E)
    (hasGrace infusedHabit committedSin repents : E → Prop)
    (gift : hasGrace innocent)
    (infusion : ∀ x, hasGrace x → infusedHabit x)
    (innocence : ¬ committedSin innocent)
    (object : ∀ x, repents x → committedSin x)
    : infusedHabit innocent ∧ ¬ repents innocent := ⟨infusion innocent gift, fun h => innocence (object innocent h)⟩

/-- ST Suppl. 16.2. Penance in the state of glory. -/
theorem a_remaining_habit_can_have_a_new_act_at_the_end
    (E : Type)
    (blessed : E)
    (oncePenitent retainsHabit givesThanks presentlySorrowful : E → Prop)
    (past : oncePenitent blessed)
    (persistence : ∀ x, oncePenitent x → retainsHabit x)
    (finalAct : ∀ x, retainsHabit x → givesThanks x)
    (joy : ¬ presentlySorrowful blessed)
    : retainsHabit blessed ∧ givesThanks blessed ∧ ¬ presentlySorrowful blessed := ⟨persistence blessed past, finalAct blessed (persistence blessed past), joy⟩

/-- ST Suppl. 16.3. The penitential habit and angelic choice. -/
theorem irremissible_fault_provides_no_object_for_penitential_virtue
    (E : Type)
    (fallen : E)
    (remissibleFault canExercise bearsHabit : E → Prop)
    (finalChoice : ¬ remissibleFault fallen)
    (matter : ∀ x, canExercise x → remissibleFault x)
    (capacity : ∀ x, bearsHabit x → canExercise x)
    : ¬ bearsHabit fallen := fun h => finalChoice (matter fallen (capacity fallen h))

end Aquinas.Supplement
