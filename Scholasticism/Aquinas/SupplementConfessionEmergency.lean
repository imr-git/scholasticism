import Scholasticism.Aquinas.SupplementConfessionJurisdiction

namespace Aquinas.Supplement

/-- ST Suppl. 8.6. Jurisdiction near death (objection 1). -/
theorem absence_of_ordinary_jurisdiction_excludes_absolution_only_if_emergency_authorization_is_excluded
    (E : Type)
    (priest : E)
    (ordinaryJurisdiction mayAbsolveDying : E → Prop)
    (outsider : ¬ ordinaryJurisdiction priest)
    (restriction : ∀ x, mayAbsolveDying x → ordinaryJurisdiction x)
    : ¬ mayAbsolveDying priest := fun h => outsider (restriction priest h)

/-- ST Suppl. 8.6. The survivor’s return (objection 2). -/
theorem return_to_the_parish_priest_would_imply_incomplete_absolution_only_if_the_only_reason_were_a_new_absolution
    (E : Type)
    (survivor : E)
    (mustReturn fullyAbsolved : E → Prop)
    (pastoralDuty : mustReturn survivor)
    (proposedInference : ∀ x, mustReturn x → ¬ fullyAbsolved x)
    : ¬ fullyAbsolved survivor := proposedInference survivor pastoralDuty

/-- ST Suppl. 8.6. The further comparison with emergency baptism (objection 3). -/
theorem the_baptismal_parity_of_a_lay_and_an_outside_minister_cannot_decide_absolution_without_parity_for_penance
    (E : Type)
    (lay outsider : E)
    (mayBaptize mayAbsolve : E → Prop)
    (first : mayBaptize lay)
    (second : mayBaptize outsider)
    (layLimit : ¬ mayAbsolve lay)
    (proposedParity : ∀ x y, mayBaptize x → mayBaptize y → (mayAbsolve x ↔ mayAbsolve y))
    : ¬ mayAbsolve outsider := fun h => layLimit ((proposedParity lay outsider first second).mpr h)

/-- ST Suppl. 8.6. Necessity and a right ordinarily limited (contrary argument 1). -/
theorem the_argument_from_bodily_necessity_requires_an_analogy_to_emergency_spiritual_access
    (E : Type)
    (dying : E)
    (extremeNeed accessOutsideOrdinaryClaim mayApproachOtherPriest : E → Prop)
    (necessity : extremeNeed dying)
    (temporalAnalogy : ∀ x, extremeNeed x → accessOutsideOrdinaryClaim x)
    (spiritualComparison : ∀ x, accessOutsideOrdinaryClaim x → extremeNeed x → mayApproachOtherPriest x)
    : mayApproachOtherPriest dying := spiritualComparison dying (temporalAnalogy dying necessity) necessity

/-- ST Suppl. 8.6. Authorities in the Master’s text (contrary argument 2). -/
theorem the_emergency_authority_cited_in_the_sentences_applies_where_the_bishop_is_absent_and_extreme_necessity_urges
    (E : Type)
    (caseAtDeath : E)
    (bishopAbsent extremeNecessity mayReconcile : E → Prop)
    (absence : bishopAbsent caseAtDeath)
    (danger : extremeNecessity caseAtDeath)
    (authority : ∀ x, bishopAbsent x → extremeNecessity x → mayReconcile x)
    : mayReconcile caseAtDeath := authority caseAtDeath absence danger

/-- ST Suppl. 8.6. Use of jurisdiction by another’s authorization (reply 1). -/
theorem authorized_exercise_is_compatible_with_lack_of_an_ordinary_jurisdictional_title
    (E : Type)
    (priest : E)
    (ordinaryTitle emergencyCommission mayExercise : E → Prop)
    (ordinaryLimit : ¬ ordinaryTitle priest)
    (churchConsent : emergencyCommission priest)
    (delegation : ∀ x, emergencyCommission x → mayExercise x)
    : mayExercise priest ∧ ¬ ordinaryTitle priest := ⟨delegation priest churchConsent, ordinaryLimit⟩

/-- ST Suppl. 8.6. Notification and the offer of satisfaction (reply 2). -/
theorem giving_notice_to_the_ordinary_does_not_require_a_second_absolution_of_the_same_fault
    (E : Type)
    (survivor : E)
    (shouldGiveNotice alreadyAbsolved needsSameAbsolution : E → Prop)
    (notification : shouldGiveNotice survivor)
    (pardon : alreadyAbsolved survivor)
    (completion : ∀ x, alreadyAbsolved x → ¬ needsSameAbsolution x)
    : shouldGiveNotice survivor ∧ ¬ needsSameAbsolution survivor := ⟨notification, completion survivor pardon⟩

/-- ST Suppl. 8.6. Where the sacramental power is located (reply 3). -/
theorem the_difference_between_the_sanctified_element_and_the_sanctified_minister_breaks_the_analogy
    (E : Type)
    (lay : E)
    (mayBaptize priestlyCharacter mayAbsolveInPenance : E → Prop)
    (element : mayBaptize lay)
    (layStatus : ¬ priestlyCharacter lay)
    (ministerialPower : ∀ x, mayAbsolveInPenance x → priestlyCharacter x)
    : mayBaptize lay ∧ ¬ mayAbsolveInPenance lay := ⟨element, fun h => layStatus (ministerialPower lay h)⟩

/-- ST Suppl. 8.7. Pleasure as an alleged measure of penalty (objection 1). -/
theorem if_severity_tracked_pleasure_alone_it_could_rank_a_lesser_fault_more_severely
    (E : Type)
    (lesser greater : E)
    (pleasure guilt penalty : E → Nat)
    (guiltOrder : guilt lesser < guilt greater)
    (pleasureOrder : pleasure greater < pleasure lesser)
    (singleMeasure : ∀ x y, pleasure x < pleasure y → penalty x < penalty y)
    : guilt lesser < guilt greater ∧ penalty greater < penalty lesser := ⟨guiltOrder, singleMeasure greater lesser pleasureOrder⟩

/-- ST Suppl. 8.7. Seven days and seven years (objection 2). -/
theorem identical_moral_obligation_and_unequal_penalties_would_refute_one_unqualified_measure
    (E : Type)
    (old newOrder : E)
    (moralDuty assignedPenalty : E → Nat)
    (samePrecept : moralDuty old = moralDuty newOrder)
    (differentTerms : assignedPenalty old ≠ assignedPenalty newOrder)
    : ¬ (∀ x y, moralDuty x = moralDuty y → assignedPenalty x = assignedPenalty y) := fun h => differentTerms (h old newOrder samePrecept)

/-- ST Suppl. 8.7. The cleric’s longer canonical penance (objection 3). -/
theorem the_seven_and_ten_year_tariffs_reverse_the_guilt_order_assumed_by_the_objection
    (E : Type)
    (layDeed clericalDeed : E)
    (gravity termYears : E → Nat)
    (guiltOrder : gravity clericalDeed < gravity layDeed)
    (layTariff : termYears layDeed = 7)
    (clericalTariff : termYears clericalDeed = 10)
    : ¬ (∀ x y, gravity x < gravity y → termYears x ≤ termYears y) := by
  intro h
  have wrong := h clericalDeed layDeed guiltOrder
  rw [clericalTariff, layTariff] at wrong
  exact (by decide : ¬ (10 : Nat) ≤ 7) wrong

/-- ST Suppl. 8.7. The accidental spillage case (objection 4). -/
theorem a_shorter_tariff_for_a_sacral_accident_would_reverse_an_order_based_solely_on_the_object_offended
    (E : Type)
    (spill other : E)
    (objectGravity penalty : E → Nat)
    (objectComparison : objectGravity other < objectGravity spill)
    (assessed : penalty spill < penalty other)
    : ¬ (∀ x y, objectGravity x < objectGravity y → penalty x ≤ penalty y) := fun h => Nat.not_le_of_gt assessed (h other spill objectComparison)

/-- ST Suppl. 8.7. Measure for measure (contrary argument 1). -/
theorem an_interpretation_of_measure_to_measure_yields_proportionality_for_the_debt_assessed
    (E : Type)
    (lesser greater : E)
    (faultMeasure debtMeasure : E → Nat)
    (sourceOrder : faultMeasure lesser < faultMeasure greater)
    (isaiahReading : ∀ x y, faultMeasure x < faultMeasure y → debtMeasure x < debtMeasure y)
    : debtMeasure lesser < debtMeasure greater := isaiahReading lesser greater sourceOrder

/-- ST Suppl. 8.7. Restoring equality in justice (contrary argument 2). -/
theorem restoration_of_equality_requires_a_payment_corresponding_to_the_debt
    (debt paid : Nat)
    (noShortfall : debt ≤ paid)
    (noExcess : paid ≤ debt)
    : paid = debt := Nat.le_antisymm noExcess noShortfall

/-- ST Suppl. 8.7. Delight and self-exaltation (reply 1). -/
theorem lesser_pleasure_does_not_exclude_greater_self_exaltation_in_a_graver_fault
    (E : Type)
    (first second : E)
    (pleasure selfExaltation : E → Nat)
    (lessPleasure : pleasure first < pleasure second)
    (greaterPride : selfExaltation second < selfExaltation first)
    : ¬ (∀ x y, pleasure x < pleasure y → selfExaltation x ≤ selfExaltation y) := fun h => Nat.not_le_of_gt greaterPride (h first second lessPleasure)

/-- ST Suppl. 8.7. Different objects of expiation (reply 2). -/
theorem release_from_ritual_irregularity_does_not_entail_release_from_every_penal_debt
    (E : Type)
    (person : E)
    (freedFromIrregularity stillOwesDebt : E → Prop)
    (oldRite : freedFromIrregularity person)
    (outstanding : stillOwesDebt person)
    : ¬ (∀ x, freedFromIrregularity x → ¬ stillOwesDebt x) := fun h => h person oldRite outstanding

/-- ST Suppl. 8.7. The medicinal end of the clerical tariff (reply 3). -/
theorem a_precautionary_tariff_can_exceed_the_underlying_debt_without_increasing_that_debt
    (assessedDebt remedialTariff : Nat)
    (riskToOthers : assessedDebt < remedialTariff)
    : remedialTariff ≠ assessedDebt := Ne.symm (Nat.ne_of_lt riskToOthers)

/-- ST Suppl. 8.7. Voluntary and involuntary spillage (reply 4). -/
theorem different_intentions_can_change_the_comparison_while_the_physical_event_is_the_same_kind
    (E F : Type)
    (accident deliberate : E)
    (eventKind : E → F)
    (voluntary : E → Prop)
    (sameExternalKind : eventKind accident = eventKind deliberate)
    (unchosen : ¬ voluntary accident)
    (intended : voluntary deliberate)
    : eventKind accident = eventKind deliberate ∧ accident ≠ deliberate := ⟨sameExternalKind, fun h => unchosen (h ▸ intended)⟩

end Aquinas.Supplement
