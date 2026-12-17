import Scholasticism.Aquinas.SupplementDiscretionAndRatification

namespace Aquinas.Supplement

/-- ST Suppl. 43.3. The analogy with money already promised (objection 1). -/
theorem entry_into_religion_would_violate_a_previous_promise_if_self_dedication_transferred_an_already_alienated_good
    (E : Type)
    (promisedMoney personalDedication : E)
    (alreadyAssigned mayOfferElsewhere : E → Prop)
    (money : alreadyAssigned promisedMoney)
    (assimilation : alreadyAssigned promisedMoney → alreadyAssigned personalDedication)
    (propertyRule : ∀ x, alreadyAssigned x → ¬ mayOfferElsewhere x)
    : ¬ mayOfferElsewhere personalDedication := propertyRule personalDedication (assimilation money)

/-- ST Suppl. 43.3. Departure to a distant region (objection 2). -/
theorem the_requirement_to_wait_depends_on_the_continuation_of_doubt_about_the_absent_party
    (E : Type)
    (absentParty : E)
    (uncertain mustWait : E → Prop)
    (absenceAsDoubt : uncertain absentParty)
    (saferCourse : ∀ x, uncertain x → mustWait x)
    : mustWait absentParty := saferCourse absentParty absenceAsDoubt

/-- ST Suppl. 43.3. Illness and punishment (objection 3). -/
theorem loss_after_illness_would_be_unjust_punishment_if_every_adverse_consequence_were_a_new_penalty
    (E : Type)
    (illParty : E)
    (lossFromIllness newlyPunished justLoss : E → Prop)
    (loss : lossFromIllness illParty)
    (identification : ∀ x, lossFromIllness x → newlyPunished x)
    (justiceRule : ∀ x, newlyPunished x → ¬ justLoss x)
    : ¬ justLoss illParty := justiceRule illParty (identification illParty loss)

/-- ST Suppl. 43.3. An impediment arising from another’s conduct (objection 4). -/
theorem a_change_of_affinity_would_be_excluded_as_a_ground_if_it_punished_the_other_party_for_someone_elses_fault
    (E : Type)
    (innocentParty : E)
    (losesExpectedUnion punishedForAnother permissible : E → Prop)
    (effect : losesExpectedUnion innocentParty)
    (punitiveReading : ∀ x, losesExpectedUnion x → punishedForAnother x)
    (justiceRule : ∀ x, punishedForAnother x → ¬ permissible x)
    : ¬ permissible innocentParty := justiceRule innocentParty (punitiveReading innocentParty effect)

/-- ST Suppl. 43.3. Retraction by mutual consent (objection 5). -/
theorem mutual_release_would_be_excluded_if_retracting_a_promise_were_always_fickleness
    (E : Type)
    (mutualRelease : E)
    (retracts fickle tolerated : E → Prop)
    (retraction : retracts mutualRelease)
    (universalReading : ∀ x, retracts x → fickle x)
    (practice : ∀ x, fickle x → ¬ tolerated x)
    : ¬ tolerated mutualRelease := practice mutualRelease (universalReading mutualRelease retraction)

/-- ST Suppl. 43.3. Conduct during the intervening period (objection 6). -/
theorem the_absence_of_present_marital_rights_excludes_any_breach_only_if_the_promise_protects_no_future_fidelity
    (E : Type)
    (interval : E)
    (presentMaritalRight violatesPromise : E → Prop)
    (preliminary : ¬ presentMaritalRight interval)
    (soleBasis : ∀ x, violatesPromise x → presentMaritalRight x)
    : ¬ violatesPromise interval := fun h => preliminary (soleBasis interval h)

/-- ST Suppl. 43.3. An earlier sale and a later contract (objection 7). -/
theorem the_priority_of_an_earlier_sale_transfers_to_a_betrothal_only_if_a_present_marriage_is_of_the_same_kind_as_an_earlier_promise
    (E : Type)
    (earlierPromise laterMarriage : E)
    (sameContractKind displaces : E → E → Prop)
    (assimilation : sameContractKind earlierPromise laterMarriage)
    (priorityRule : ∀ x y, sameContractKind x y → ¬ displaces y x)
    : ¬ displaces laterMarriage earlierPromise := priorityRule earlierPromise laterMarriage assimilation

/-- ST Suppl. 43.3. Dissolving what was never constituted (objection 8). -/
theorem absence_of_a_true_earlier_promise_precludes_strict_dissolution_of_that_promise
    (E : Type)
    (arrangement : E)
    (trueBetrothal strictlyDissolved : E → Prop)
    (ageDefect : ¬ trueBetrothal arrangement)
    (presupposition : ∀ x, strictlyDissolved x → trueBetrothal x)
    : ¬ strictlyDissolved arrangement := fun h => ageDefect (presupposition arrangement h)

inductive HistoricalGroundToEndBetrothal where
  | religiousLife | distantDeparture | subsequentIllness | interveningAffinity | mutualRelease | infidelity | presentMarriageElsewhere | defectOfAge
  deriving DecidableEq

def operatesByLawItself : HistoricalGroundToEndBetrothal → Bool
  | .religiousLife => true
  | .distantDeparture => false
  | .subsequentIllness => false
  | .interveningAffinity => false
  | .mutualRelease => false
  | .infidelity => false
  | .presentMarriageElsewhere => true
  | .defectOfAge => false

theorem the_eight_discussed_grounds_partition_into_two_automatic_cases_and_six_for_ecclesial_judgment (ground : HistoricalGroundToEndBetrothal) :
    (operatesByLawItself ground = true ↔ ground = .religiousLife ∨ ground = .presentMarriageElsewhere) ∧
    (operatesByLawItself ground = false ↔ ground ≠ .religiousLife ∧ ground ≠ .presentMarriageElsewhere) := by
  cases ground <;> decide

/-- ST Suppl. 43.3. Spiritual death as an analogy of release (reply 1). -/
theorem religious_profession_terminates_the_preliminary_spiritual_undertaking_under_the_spiritual_death_analogy
    (E : Type)
    (profession : E)
    (spiritualDeath releasesPreliminaryPromise : E → Prop)
    (religiousProfession : spiritualDeath profession)
    (purelySpiritualBond : ∀ x, spiritualDeath x → releasesPreliminaryPromise x)
    : releasesPreliminaryPromise profession := purelySpiritualBond profession religiousProfession

/-- ST Suppl. 43.3. After the appointed time (reply 2). -/
theorem missing_the_appointed_time_can_release_the_innocent_party_without_excusing_the_person_who_caused_the_breach
    (E : Type)
    (innocent defaulter : E)
    (timelyOnOwnSide causedBreach freeToMarry owesPenance : E → Prop)
    (differentCases : timelyOnOwnSide innocent ∧ causedBreach defaulter)
    (release : ∀ x, timelyOnOwnSide x → freeToMarry x)
    (accountability : ∀ x, causedBreach x → owesPenance x)
    : freeToMarry innocent ∧ owesPenance defaulter := ⟨release innocent differentCases.1, accountability defaulter differentCases.2⟩

/-- ST Suppl. 43.3. Distinguishing a loss from a further punishment (reply 3). -/
theorem suffering_a_loss_through_a_prior_affliction_does_not_of_itself_identify_an_additional_penalty
    (E : Type)
    (caseOfIllness : E)
    (seriousChange exposesToLoss imposedAsPunishment : E → Prop)
    (change : seriousChange caseOfIllness)
    (consequence : ∀ x, seriousChange x → exposesToLoss x)
    (noNewPenalty : ¬ imposedAsPunishment caseOfIllness)
    : ¬ (∀ x, exposesToLoss x → imposedAsPunishment x) := fun h => noNewPenalty (h caseOfIllness (consequence caseOfIllness change))

/-- ST Suppl. 43.3. An impediment arising before the promised effect (reply 4). -/
theorem a_later_impediment_can_block_the_prospective_effect_of_a_promise_without_denoting_a_defect_at_its_origin
    (E : Type)
    (earlier laterTime : E)
    (impediment mayMarryUnderPromise : E → Prop)
    (timing : ¬ impediment earlier ∧ impediment laterTime)
    (conditionForEffect : ∀ t, mayMarryUnderPromise t → ¬ impediment t)
    : ¬ impediment earlier ∧ ¬ mayMarryUnderPromise laterTime := ⟨timing.1, fun h => conditionForEffect laterTime h timing.2⟩

/-- ST Suppl. 43.3. What the decretal’s analogy supports (reply 5). -/
theorem a_legitimate_mutual_release_after_changed_expectations_refutes_the_claim_that_every_retraction_is_fickle
    (E : Type)
    (caseOfRelease : E)
    (mutuallyRetracted supportedByDecretal fickle : E → Prop)
    (agreement : mutuallyRetracted caseOfRelease)
    (analogyOfPartnership : supportedByDecretal caseOfRelease)
    (interpretiveRule : ∀ x, supportedByDecretal x → ¬ fickle x)
    : ¬ (∀ x, mutuallyRetracted x → fickle x) := fun h => interpretiveRule caseOfRelease analogyOfPartnership (h caseOfRelease agreement)

/-- ST Suppl. 43.3. Present rights and future trust (reply 6). -/
theorem the_loss_of_reason_to_trust_future_fidelity_can_exist_before_any_present_marital_right
    (E : Type)
    (caseAtIssue : E)
    (presentMaritalRight reasonableSuspicion maySeekRelease : E → Prop)
    (preliminary : ¬ presentMaritalRight caseAtIssue)
    (laterConduct : reasonableSuspicion caseAtIssue)
    (precaution : ∀ x, reasonableSuspicion x → maySeekRelease x)
    : ¬ presentMaritalRight caseAtIssue ∧ maySeekRelease caseAtIssue := ⟨preliminary, precaution caseAtIssue laterConduct⟩

/-- ST Suppl. 43.3. The stronger contract (reply 7). -/
theorem a_stronger_present_contract_can_displace_a_preliminary_promise_without_violating_a_rule_for_equal_contracts
    (E : Type)
    (betrothal marriage : E)
    (force : E → Nat)
    (displaces : E → E → Prop)
    (ranks : force betrothal < force marriage)
    (priority : ∀ x y, force x < force y → displaces y x)
    : force betrothal ≠ force marriage ∧ displaces marriage betrothal := ⟨Nat.ne_of_lt ranks, priority betrothal marriage ranks⟩

/-- ST Suppl. 43.3. Clarifying an apparent undertaking (reply 8). -/
theorem a_declaration_can_disclaim_an_apparent_arrangement_even_when_there_is_no_actual_betrothal_to_dissolve
    (E : Type)
    (arrangement : E)
    (apparent trulyBinding declarationAppropriate : E → Prop)
    (appearance : apparent arrangement ∧ ¬ trulyBinding arrangement)
    (publicClarification : ∀ x, apparent x → ¬ trulyBinding x → declarationAppropriate x)
    : ¬ trulyBinding arrangement ∧ declarationAppropriate arrangement := ⟨appearance.2, publicClarification arrangement appearance.1 appearance.2⟩

end Aquinas.Supplement
