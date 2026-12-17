import Scholasticism.Aquinas.SupplementReleaseFromCensure

namespace Aquinas.Supplement

/-- ST Suppl. 25.1. Who must supply the measure? (objection 1). -/
theorem a_requirement_of_exact_penal_measure_would_exclude_remission_only_if_the_same_person_had_to_bear_every_part
    (offense personalBurden otherPayment : Nat)
    (measure : personalBurden + otherPayment = offense)
    (positiveOther : 0 < otherPayment)
    : personalBurden < offense := measure ▸ Nat.lt_add_of_pos_right positiveOther

/-- ST Suppl. 25.1. The sentence of a superior (objection 2). -/
theorem a_subordinate_cannot_cancel_a_divinely_assessed_debt_by_his_own_authority_under_the_nonoverride_rule
    (E : Type)
    (debt : E)
    (assessedByGod canceledByInferiorAlone : E → Prop)
    (assessment : assessedByGod debt)
    (subordination : ∀ x, assessedByGod x → ¬ canceledByInferiorAlone x)
    : ¬ canceledByInferiorAlone debt := subordination debt assessment

/-- ST Suppl. 25.1. The sacramental power of excellence (objection 3). -/
theorem christological_exclusivity_would_bar_an_indulgence_only_if_it_produced_the_sacramental_effect_without_a_sacrament
    (E : Type)
    (distributor christ : E)
    (actsByExcellence grantsIndulgence : E → Prop)
    (distinct : distributor ≠ christ)
    (soleExcellence : ∀ x, actsByExcellence x → x = christ)
    (assumedMechanism : ∀ x, grantsIndulgence x → actsByExcellence x)
    : ¬ grantsIndulgence distributor := fun h => distinct (soleExcellence distributor (assumedMechanism distributor h))

/-- ST Suppl. 25.1. The loss of practice as medicine (objection 4). -/
theorem removal_of_the_personal_exercise_would_frustrate_the_remedial_end_only_if_no_other_preventive_good_were_available
    (E : Type)
    (grant : E)
    (removesExercise offersOtherRemedy preservesRemedy : E → Prop)
    (waivesPersonalWork : removesExercise grant)
    (noAlternative : ¬ offersOtherRemedy grant)
    (condition : ∀ x, removesExercise x → preservesRemedy x → offersOtherRemedy x)
    : ¬ preservesRemedy grant := fun h => noAlternative (condition grant waivesPersonalWork h)

/-- ST Suppl. 25.1. Forgiving in the person of Christ (contrary argument 1). -/
theorem the_pauline_instance_reaches_a_later_office_only_under_a_comparable_authority_to_distribute
    (E : Type)
    (paul pontiff : E)
    (remitsInChrist : E → Prop)
    (atLeastAsMuchPower : E → E → Prop)
    (apostolic : remitsInChrist paul)
    (comparison : atLeastAsMuchPower pontiff paul)
    (scope : ∀ x y, atLeastAsMuchPower x y → remitsInChrist y → remitsInChrist x)
    : remitsInChrist pontiff := scope pontiff paul comparison apostolic

/-- ST Suppl. 25.1. Universal practice and Peter’s faith (contrary argument 2). -/
theorem ecclesial_approval_excludes_utter_inefficacy_under_the_stated_authority_principle
    (E : Type)
    (indulgences : E)
    (universallyApproved whollyIneffective : E → Prop)
    (practice : universallyApproved indulgences)
    (doctrinalPremise : ∀ x, universallyApproved x → ¬ whollyIneffective x)
    : ¬ whollyIneffective indulgences := doctrinalPremise indulgences practice

/-- ST Suppl. 25.1. The full measure and its bearer (reply 1). -/
theorem substituted_payment_preserves_the_total_even_when_the_debtor_bears_less_than_the_total
    (debt ownShare vicariousShare : Nat)
    (satisfied : ownShare + vicariousShare = debt)
    (volunteered : 0 < vicariousShare)
    : ownShare < debt ∧ ownShare + vicariousShare = debt := ⟨satisfied ▸ Nat.lt_add_of_pos_right volunteered, satisfied⟩

/-- ST Suppl. 25.1. A payment supplied to the debtor (reply 2). -/
theorem receiving_a_means_of_payment_can_extinguish_a_debt_without_reducing_its_original_assessment
    (assessed received : Nat)
    (sufficient : assessed ≤ received)
    : assessed - received = 0 := Nat.sub_eq_zero_of_le sufficient

/-- ST Suppl. 25.1. Two different ways of discharging a liability (reply 3). -/
theorem application_of_common_satisfaction_can_reduce_the_debt_without_a_new_sacramental_absolution
    (E F : Type)
    (penitent : E)
    (work : F)
    (common : F → Prop)
    (assigned credited : F → E → Prop)
    (debtReduced receivesNewSacramentalAbsolution : E → Prop)
    (treasury : common work)
    (distribution : assigned work penitent)
    (connection : ∀ w p, common w → assigned w p → credited w p)
    (satisfaction : ∀ w p, credited w p → debtReduced p)
    (comparison : ¬ receivesNewSacramentalAbsolution penitent)
    : debtReduced penitent ∧ ¬ receivesNewSacramentalAbsolution penitent := ⟨satisfaction_assigned_from_a_common_stock_can_be_credited_to_an_individual E F penitent work common assigned credited debtReduced treasury distribution connection satisfaction, comparison⟩

/-- ST Suppl. 25.1. Grace and personal exercise as remedies (reply 4). -/
theorem the_affection_for_a_pious_cause_can_supply_a_preventive_benefit_through_disposition_to_grace
    (E : Type)
    (recipient : E)
    (devotedToCause disposedToGrace helpedAgainstSin : E → Prop)
    (affection : devotedToCause recipient)
    (disposition : ∀ x, devotedToCause x → disposedToGrace x)
    (medicine : ∀ x, disposedToGrace x → helpedAgainstSin x)
    : helpedAgainstSin recipient := medicine recipient (disposition recipient affection)

/-- ST Suppl. 25.2. Who fixes the amount? (objection 1). -/
theorem a_sacramental_limit_would_bound_an_indulgence_only_if_both_quantities_were_set_in_the_same_way
    (confessionalLimit proclaimed actual : Nat)
    (sacramentalRuleTransferred : actual ≤ confessionalLimit)
    (largerAnnouncement : confessionalLimit < proclaimed)
    : actual < proclaimed := Nat.lt_of_le_of_lt sacramentalRuleTransferred largerAnnouncement

/-- ST Suppl. 25.2. Should one abandon all other works? (objection 2). -/
theorem making_debt_reduction_the_only_end_would_neglect_works_ordered_to_a_different_reward
    (E : Type)
    (work : E)
    (increasesEssentialReward chosenForImmediateDebt : E → Prop)
    (fruit : increasesEssentialReward work)
    (opportunityCost : ¬ chosenForImmediateDebt work)
    : ¬ (∀ x, increasesEssentialReward x → chosenForImmediateDebt x) := fun all => opportunityCost (all work fruit)

/-- ST Suppl. 25.2. Three gifts of a denarius (objection 3). -/
theorem three_equal_fixed_thirds_cover_one_original_debt_if_each_is_awarded_in_full
    (oneThird initial : Nat)
    (fixedThirds : initial = oneThird + oneThird + oneThird)
    : initial - (oneThird + oneThird + oneThird) = 0 := fixedThirds ▸ Nat.sub_self _

/-- ST Suppl. 25.2. Residents, visitors and repeated visits (objection 4). -/
theorem a_flat_announced_measure_can_be_equal_for_visitors_with_unequal_journeys
    (E : Type)
    (nearby distant : E)
    (miles announced : E → Nat)
    (distance : miles nearby < miles distant)
    (sameGrant : announced nearby = announced distant)
    : ¬ (∀ x y, miles x < miles y → announced x < announced y) := fun h => Nat.ne_of_lt (h nearby distant distance) sameGrant

/-- ST Suppl. 25.2. A reason for granting and a measure of the grant (objection 5). -/
theorem identifying_the_cause_for_distribution_with_a_ceiling_on_the_amount_would_exclude_the_announced_excess
    (fairValue announced actual : Nat)
    (proposedUpperBound : actual ≤ fairValue)
    (announcedExcess : fairValue < announced)
    : actual < announced := Nat.lt_of_le_of_lt proposedUpperBound announcedExcess

/-- ST Suppl. 25.2. God has no need of deceit (contrary argument 1). -/
theorem truthful_announcement_of_a_specified_measure_excludes_a_smaller_effect_under_its_qualifications
    (announced actual : Nat)
    (truthful : Prop)
    (ecclesialTruth : truthful)
    (meaning : truthful → actual = announced)
    : ¬ actual < announced := by
  rw [meaning ecclesialTruth]
  exact Nat.lt_irrefl announced

/-- ST Suppl. 25.2. The standing of public preaching (contrary argument 2). -/
theorem the_universal_imputation_of_grave_false_preaching_fails_if_there_is_one_faithful_preacher
    (E : Type)
    (preacher : E)
    (faithfullyPreaches gravelyFalsifies : E → Prop)
    (faithfulWitness : faithfullyPreaches preacher)
    (incompatibility : ∀ x, faithfullyPreaches x → ¬ gravelyFalsifies x)
    : ¬ (∀ x, gravelyFalsifies x) := fun all => incompatibility preacher faithfulWitness (all preacher)

/-- ST Suppl. 25.2. Discretion, sacramental measure and misuse (reply 1). -/
theorem a_grant_can_confer_its_declared_share_even_when_the_distributor_acts_imprudently
    (E : Type)
    (grant : E)
    (validAllocation imprudentlyDistributed givesFullEffect : E → Prop)
    (authority : validAllocation grant)
    (misuse : imprudentlyDistributed grant)
    (commonGoods : ∀ x, validAllocation x → givesFullEffect x)
    : imprudentlyDistributed grant ∧ givesFullEffect grant := ⟨misuse, commonGoods grant authority⟩

/-- ST Suppl. 25.2. Two orderings of the goods sought (reply 2). -/
theorem an_act_can_be_inferior_for_immediate_debt_reduction_and_superior_for_essential_reward
    (E : Type)
    (work grant : E)
    (relief merit : E → Nat)
    (fasterRelief : relief work < relief grant)
    (greaterMerit : merit grant < merit work)
    : ¬ (∀ x y, relief x < relief y → merit x ≤ merit y) := fun h => Nat.not_le_of_gt greaterMerit (h work grant fasterRelief)

/-- ST Suppl. 25.2. A contribution fitting the contributor (reply 3). -/
theorem equal_donations_can_satisfy_one_contributors_fitting_measure_and_fall_short_of_anothers
    (gift poorMeasure richMeasure : Nat)
    (poorAdequate : poorMeasure ≤ gift)
    (richShort : gift < richMeasure)
    : poorMeasure < richMeasure ∧ ¬ richMeasure ≤ gift := ⟨Nat.lt_of_le_of_lt poorAdequate richShort, Nat.not_le_of_gt richShort⟩

/-- ST Suppl. 25.2. Distance and the terms governing frequency (reply 4). -/
theorem a_single_award_per_period_and_a_recurring_award_diverge_on_a_second_visit
    (visits oneAward : Nat)
    (secondVisit : visits = 2)
    (positive : 0 < oneAward)
    : oneAward < visits * oneAward := by
  rw [secondVisit, Nat.two_mul]
  exact Nat.lt_add_of_pos_right positive

/-- ST Suppl. 25.2. Charity and directed intention (reply 5). -/
theorem a_valid_cause_can_link_the_donors_intention_to_the_recipient_without_setting_the_numeric_amount
    (E : Type)
    (first second : E)
    (piousCause : E → Prop)
    (causeValue credit : E → Nat)
    (legitimate : piousCause first ∧ piousCause second)
    (equalCause : causeValue first = causeValue second)
    (variedDistribution : credit first ≠ credit second)
    : ¬ (∀ x y, piousCause x → piousCause y → causeValue x = causeValue y → credit x = credit y) := fun h => variedDistribution (h first second legitimate.1 legitimate.2 equalCause)

/-- ST Suppl. 25.3. The objection from simony (objection 1). -/
theorem sale_of_a_spiritual_good_for_a_temporal_price_is_excluded_under_the_objections_classification
    (E : Type)
    (transaction : E)
    (spiritualForTemporal simoniacal permissible : E → Prop)
    (assumedBargain : spiritualForTemporal transaction)
    (classification : ∀ x, spiritualForTemporal x → simoniacal x)
    (prohibition : ∀ x, simoniacal x → ¬ permissible x)
    : ¬ permissible transaction := prohibition transaction (classification transaction assumedBargain)

/-- ST Suppl. 25.3. The greater need for spiritual help (objection 2). -/
theorem the_argument_from_more_necessary_spiritual_aid_needs_both_an_absence_claim_and_a_monotonicity_rule
    (E : Type)
    (spiritual temporal : E)
    (moreNecessary : E → E → Prop)
    (possibleOccasion : E → Prop)
    (rank : moreNecessary spiritual temporal)
    (allegedAbsence : ¬ possibleOccasion spiritual)
    (transfer : ∀ x y, moreNecessary x y → possibleOccasion y → possibleOccasion x)
    : ¬ possibleOccasion temporal := fun h => allegedAbsence (transfer spiritual temporal rank h)

/-- ST Suppl. 25.3. Pilgrimage and alms (contrary argument 1). -/
theorem ecclesial_practice_supplies_an_instance_of_a_temporal_work_attached_to_a_grant
    (E : Type)
    (alms : E)
    (bodilyOrMaterial attachedToGrant : E → Prop)
    (material : bodilyOrMaterial alms)
    (practice : attachedToGrant alms)
    : ∃ x, bodilyOrMaterial x ∧ attachedToGrant x := ⟨alms, material, practice⟩

/-- ST Suppl. 25.3. An indulgence for prayer (reply 2). -/
theorem an_historical_grant_for_prayer_refutes_the_absence_of_grants_for_purely_spiritual_works
    (E : Type)
    (prayer : E)
    (purelySpiritual grantAttached : E → Prop)
    (act : purelySpiritual prayer)
    (innocent : grantAttached prayer)
    : ¬ (∀ x, purelySpiritual x → ¬ grantAttached x) := fun h => h prayer act innocent

end Aquinas.Supplement
