import Scholasticism.Aquinas.SupplementContritionIntensity

namespace Aquinas.Supplement

/-- ST Suppl. 4.1. Shame after pardon (objection 1). -/
theorem the_objection_transfers_the_cessation_of_shame_to_the_cessation_of_sorrow
    (E : Type)
    (afterPardon : E)
    (ashamed sorrowful : E → Prop)
    (remitted : ¬ ashamed afterPardon)
    (parallel : ∀ t, sorrowful t → ashamed t)
    : ¬ sorrowful afterPardon := fun h => remitted (parallel afterPardon h)

/-- ST Suppl. 4.1. Perfect charity and fear (objection 2). -/
theorem the_analogy_with_fear_needs_charity_to_exclude_every_painful_affection
    (E : Type)
    (contrition : E)
    (painful excludedByPerfectCharity : E → Prop)
    (punitiveElement : painful contrition)
    (proposedExtension : ∀ x, painful x → excludedByPerfectCharity x)
    : excludedByPerfectCharity contrition := proposedExtension contrition punitiveElement

/-- ST Suppl. 4.1. Does a forgiven fault leave anything in the present? (objection 3). -/
theorem the_absence_of_the_listed_remnants_would_end_grief_if_they_exhausted_its_present_grounds
    (E : Type)
    (forgiven : E)
    (guilt debt disposition lossOfInnocence : E → Prop)
    (noGuilt : ¬ guilt forgiven)
    (noDebt : ¬ debt forgiven)
    (noDisposition : ¬ disposition forgiven)
    (exhaustive : ∀ x, lossOfInnocence x → guilt x ∨ debt x ∨ disposition x)
    : ¬ lossOfInnocence forgiven := by
  intro h
  rcases exhaustive forgiven h with hg | hd | hr
  · exact noGuilt hg
  · exact noDebt hd
  · exact noDisposition hr

/-- ST Suppl. 4.1. All things working together for good (objection 4). -/
theorem a_providentially_good_outcome_would_remove_regret_only_if_it_justified_the_occasional_evil
    (E : Type)
    (fault : E)
    (occasionOfGood deservesApproval remainsRegrettable : E → Prop)
    (providence : occasionOfGood fault)
    (proposedTransfer : ∀ x, occasionOfGood x → deservesApproval x)
    (exclusion : ∀ x, deservesApproval x → ¬ remainsRegrettable x)
    : ¬ remainsRegrettable fault := exclusion fault (proposedTransfer fault providence)

/-- ST Suppl. 4.1. Comparing the parts of penance (objection 5). -/
theorem the_finite_duration_of_satisfaction_alone_does_not_establish_a_shared_duration_for_all_parts
    (E : Type)
    (completed : E)
    (stillOwesSatisfaction stillRepudiates : E → Prop)
    (finished : ¬ stillOwesSatisfaction completed)
    (proposedCoextension : ∀ t, stillRepudiates t → stillOwesSatisfaction t)
    : ¬ stillRepudiates completed := fun h => finished (proposedCoextension completed h)

/-- ST Suppl. 4.1. A chain of conditions for retaining pardon (contrary argument 1). -/
theorem the_augustinian_sequence_links_retention_of_pardon_to_retention_of_penitential_sorrow
    (E : Type)
    (retainsPardon retainsPenance retainsSorrow : E → Prop)
    (first : ∀ x, ¬ retainsPenance x → ¬ retainsPardon x)
    (second : ∀ x, ¬ retainsSorrow x → ¬ retainsPenance x)
    : ∀ x, retainsPardon x → retainsSorrow x := fun x h => Classical.byContradiction (fun hs => first x (second x hs) h)

/-- ST Suppl. 4.1. The warning of Sirach (contrary argument 2). -/
theorem the_sapiential_warning_supports_continuing_concern_given_its_penitential_reading
    (E : Type)
    (forgiven remainsWatchful retainsPenitentialConcern : E → Prop)
    (warning : ∀ x, forgiven x → remainsWatchful x)
    (reading : ∀ x, remainsWatchful x → retainsPenitentialConcern x)
    : ∀ x, forgiven x → retainsPenitentialConcern x := fun x h => reading x (warning x h)

/-- ST Suppl. 4.1. Different objects of shame and sorrow (reply 1). -/
theorem removing_present_disgrace_can_end_shame_without_removing_every_ground_for_sorrow
    (E : Type)
    (penitent : E)
    (stillDisgraced lastingHarm groundForShame groundForSorrow : E → Prop)
    (pardon : ¬ stillDisgraced penitent)
    (history : lastingHarm penitent)
    (shame : ∀ x, groundForShame x → stillDisgraced x)
    (sorrow : ∀ x, lastingHarm x → groundForSorrow x)
    : ¬ groundForShame penitent ∧ groundForSorrow penitent := ⟨fun h => pardon (shame penitent h), sorrow penitent history⟩

/-- ST Suppl. 4.1. Servility and charity (reply 2). -/
theorem the_exclusion_of_servile_fear_does_not_extend_to_sorrow_arising_from_charity
    (E : Type)
    (fear sorrow : E)
    (opposedToCharity derivesFromCharity : E → Prop)
    (servility : opposedToCharity fear)
    (sourceOfSorrow : derivesFromCharity sorrow)
    (compatible : ∀ x, derivesFromCharity x → ¬ opposedToCharity x)
    : opposedToCharity fear ∧ ¬ opposedToCharity sorrow := ⟨servility, compatible sorrow sourceOfSorrow⟩

/-- ST Suppl. 4.1. The dignity of original innocence (reply 3). -/
theorem restored_grace_does_not_make_an_earlier_fall_never_have_occurred
    (E : Type)
    (restored : E)
    (hasGrace previouslyFell enjoysOriginalInnocence : E → Prop)
    (pardon : hasGrace restored)
    (history : previouslyFell restored)
    (priorInnocence : ∀ x, enjoysOriginalInnocence x → ¬ previouslyFell x)
    : hasGrace restored ∧ ¬ enjoysOriginalInnocence restored := ⟨pardon, fun h => priorInnocence restored h history⟩

/-- ST Suppl. 4.1. The good belongs to providence (reply 4). -/
theorem an_occasional_condition_and_the_provident_cause_of_good_need_not_receive_the_same_appraisal
    (E F : Type)
    (fault providence : E)
    (growth : F)
    (occasions produces : E → F → Prop)
    (rightlyWelcomed : E → Prop)
    (occasion : occasions fault growth)
    (sourceOfGood : produces providence growth)
    (disapproval : ¬ rightlyWelcomed fault)
    (gratitude : rightlyWelcomed providence)
    : (occasions fault growth ∧ ¬ rightlyWelcomed fault) ∧ (produces providence growth ∧ rightlyWelcomed providence) := ⟨⟨occasion, disapproval⟩, sourceOfGood, gratitude⟩

/-- ST Suppl. 4.1. A quota and a continuing purpose (reply 5). -/
theorem completion_of_a_measured_task_can_leave_a_prior_commitment_in_force
    (E : Type)
    (afterPayment : E)
    (hasPaidAssessment owesMorePayment rejectsFault : E → Prop)
    (satisfaction : hasPaidAssessment afterPayment)
    (fullMeasure : ∀ t, hasPaidAssessment t → ¬ owesMorePayment t)
    (purpose : rejectsFault afterPayment)
    : ¬ owesMorePayment afterPayment ∧ rejectsFault afterPayment := ⟨fullMeasure afterPayment satisfaction, purpose⟩

/-- ST Suppl. 4.2. The command to rejoice (objection 1). -/
theorem the_objection_to_continuing_sorrow_assumes_all_joy_to_be_incompatible_with_it
    (E : Type)
    (occasion : E)
    (shouldRejoice mayGrieve : E → Prop)
    (paulineCounsel : shouldRejoice occasion)
    (proposedExclusion : ∀ t, shouldRejoice t → ¬ mayGrieve t)
    : ¬ mayGrieve occasion := proposedExclusion occasion paulineCounsel

/-- ST Suppl. 4.2. A cure after its end has been achieved (objection 2). -/
theorem a_purely_instrumental_remedy_for_one_effect_would_cease_to_be_due_when_that_effect_is_secured
    (E : Type)
    (afterFirstAct : E)
    (stillNeedsRemission mustContinueGrieving : E → Prop)
    (remission : ¬ stillNeedsRemission afterFirstAct)
    (onlyPurpose : ∀ t, mustContinueGrieving t → stillNeedsRemission t)
    : ¬ mustContinueGrieving afterFirstAct := fun h => remission (onlyPurpose afterFirstAct h)

/-- ST Suppl. 4.2. Honey mixed with bitterness (objection 3). -/
theorem bernards_mixed_image_limits_uninterrupted_affective_grief_under_the_objections_reading
    (E : Type)
    (interval : E)
    (unrelievedPassion meetsPastoralMeasure : E → Prop)
    (unmixed : unrelievedPassion interval)
    (counsel : ∀ x, meetsPastoralMeasure x → ¬ unrelievedPassion x)
    : ¬ meetsPastoralMeasure interval := fun h => counsel interval h unmixed

/-- ST Suppl. 4.2. Joy at grieving (contrary argument 1). -/
theorem the_augustinian_counsel_can_cojoin_sorrow_and_joy_taken_in_that_sorrow
    (E : Type)
    (act : E)
    (grievesAtFault rejoicesAtRepentance : E → Prop)
    (instruction : grievesAtFault act)
    (complementaryJoy : rejoicesAtRepentance act)
    : ¬ (∀ x, grievesAtFault x → ¬ rejoicesAtRepentance x) := fun h => h act instruction complementaryJoy

/-- ST Suppl. 4.2. Those who mourn (contrary argument 2). -/
theorem identifying_penitential_mourning_with_a_beatitude_supports_continuance_as_far_as_possible
    (E : Type)
    (mourning : E)
    (beatificAct worthContinuingWhenPossible : E → Prop)
    (beatitude : beatificAct mourning)
    (persistence : ∀ x, beatificAct x → worthContinuingWhenPossible x)
    : worthContinuingWhenPossible mourning := persistence mourning beatitude

/-- ST Suppl. 4.2. Worldly joy and joy in God (reply 1). -/
theorem a_joy_that_takes_the_penitential_act_as_its_object_can_coexist_with_the_act
    (E : Type)
    (penitentAct : E)
    (opposesWorldlyJoy objectOfJoyInGod : E → Prop)
    (worldly : opposesWorldlyJoy penitentAct)
    (spiritual : objectOfJoyInGod penitentAct)
    : ∃ x, opposesWorldlyJoy x ∧ objectOfJoyInGod x := ⟨penitentAct, worldly, spiritual⟩

/-- ST Suppl. 4.2. The scope of two authorities (reply 2). -/
theorem a_rule_for_worldly_or_sensitive_sadness_does_not_cover_every_rational_disapproval
    (E : Type)
    (rationalAct : E)
    (worldlySadness sensitivePassion disapprovalOfFault : E → Prop)
    (rightReason : disapprovalOfFault rationalAct)
    (noWorldliness : ¬ worldlySadness rationalAct)
    (notSensitiveAsSuch : ¬ sensitivePassion rationalAct)
    : disapprovalOfFault rationalAct ∧ ¬ (worldlySadness rationalAct ∨ sensitivePassion rationalAct) := ⟨rightReason, fun h => h.elim noWorldliness notSensitiveAsSuch⟩

/-- ST Suppl. 4.2. The scope of Bernard’s counsel (reply 3). -/
theorem bernards_counsel_about_passion_does_not_by_itself_set_a_limit_for_every_rational_act
    (E : Type)
    (rationalDispleasure : E)
    (bodilyPassion directlyAddressed : E → Prop)
    (rationalAspect : ¬ bodilyPassion rationalDispleasure)
    (bernardScope : ∀ x, directlyAddressed x → bodilyPassion x)
    : ¬ directlyAddressed rationalDispleasure := fun h => rationalAspect (bernardScope rationalDispleasure h)

/-- ST Suppl. 4.3. Charity remains (objection 1). -/
theorem lasting_charity_would_entail_lasting_contrite_sorrow_under_an_unqualified_causal_rule
    (E : Type)
    (blessed : E)
    (retainsCharity sorrowsAtFault : E → Prop)
    (charityAbides : retainsCharity blessed)
    (proposedCause : ∀ x, retainsCharity x → sorrowsAtFault x)
    : sorrowsAtFault blessed := proposedCause blessed charityAbides

/-- ST Suppl. 4.3. Greater sorrow for fault than penalty (objection 2). -/
theorem sorrow_at_purifying_penalty_can_support_sorrow_at_guilt_without_establishing_sacramental_efficacy
    (E : Type)
    (soul : E)
    (sorrowsAtPenalty sorrowsAtFault : E → Prop)
    (penalty : sorrowsAtPenalty soul)
    (strongerGround : ∀ x, sorrowsAtPenalty x → sorrowsAtFault x)
    : sorrowsAtFault soul := strongerGround soul penalty

/-- ST Suppl. 4.3. The alleged efficacy of satisfaction (objection 3). -/
theorem the_argument_from_satisfaction_uses_the_strict_sacramental_sense
    (E : Type)
    (purifyingPenalty : E)
    (satisfiesStrictly drawsEfficacyFromContrition : E → Prop)
    (classification : satisfiesStrictly purifyingPenalty)
    (dependence : ∀ x, satisfiesStrictly x → drawsEfficacyFromContrition x)
    : drawsEfficacyFromContrition purifyingPenalty := dependence purifyingPenalty classification

/-- ST Suppl. 4.3. Contrition as a sacramental part (contrary argument 1). -/
theorem a_constitutive_part_of_a_sacrament_in_exercise_requires_the_order_of_sacraments
    (E : Type)
    (hereafter : E)
    (sacramentalOrder strictSacramentalContrition : E → Prop)
    (cessation : ¬ sacramentalOrder hereafter)
    (parts : ∀ x, strictSacramentalContrition x → sacramentalOrder x)
    : ¬ strictSacramentalContrition hereafter := fun h => cessation (parts hereafter h)

/-- ST Suppl. 4.3. The complete cancellation of a debt (contrary argument 2). -/
theorem absence_of_the_power_to_cancel_the_entire_debt_excludes_the_strong_claim_about_contrition
    (E : Type)
    (soul : E)
    (hasFullMeritoriousPower canClearAllDebt : E → Prop)
    (limit : ¬ canClearAllDebt soul)
    (potency : ∀ x, hasFullMeritoriousPower x → canClearAllDebt x)
    : ¬ hasFullMeritoriousPower soul := fun h => limit (potency soul h)

/-- ST Suppl. 4.3. The recipient’s capacity (reply 1). -/
theorem the_fullness_of_joy_blocks_sorrow_despite_the_persistence_of_charity
    (E : Type)
    (blessed : E)
    (inCharity capableOfSorrow hasContriteSorrow : E → Prop)
    (loveRemains : inCharity blessed)
    (fullJoy : ¬ capableOfSorrow blessed)
    (receptivity : ∀ x, hasContriteSorrow x → capableOfSorrow x)
    : inCharity blessed ∧ ¬ hasContriteSorrow blessed := ⟨loveRemains, fun h => fullJoy (receptivity blessed h)⟩

/-- ST Suppl. 4.3. Sorrow in purgatory (reply 2). -/
theorem grace_formed_sorrow_can_lack_the_efficacy_of_contrition_in_its_full_sacramental_sense
    (E : Type)
    (soul : E)
    (sorrowsForFault hasSacramentalEfficacy contriteInStrictSense : E → Prop)
    (sorrow : sorrowsForFault soul)
    (limit : ¬ hasSacramentalEfficacy soul)
    (measure : ∀ x, contriteInStrictSense x → hasSacramentalEfficacy x)
    : sorrowsForFault soul ∧ ¬ contriteInStrictSense soul := ⟨sorrow, fun h => limit (measure soul h)⟩

/-- ST Suppl. 4.3. Two senses of satisfaction (reply 3). -/
theorem paying_a_penalty_in_the_broad_sense_does_not_require_a_new_meritorious_work
    (E : Type)
    (payment : E)
    (dischargesDebt newMeritoriousWork strictSatisfaction : E → Prop)
    (penaltyEndured : dischargesDebt payment)
    (condition : ¬ newMeritoriousWork payment)
    (strictDefinition : ∀ x, strictSatisfaction x → newMeritoriousWork x)
    : dischargesDebt payment ∧ ¬ strictSatisfaction payment := ⟨penaltyEndured, fun h => condition (strictDefinition payment h)⟩

end Aquinas.Supplement
