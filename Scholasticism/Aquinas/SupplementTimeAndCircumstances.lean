import Scholasticism.Aquinas.SupplementProportionAndVows

namespace Aquinas.Supplement

/-- ST Suppl. 64.7. Need on a feast day (objection 1). -/
theorem the_need_for_a_remedy_implies_a_specific_course_only_under_the_additional_assumption_that_no_other_remedy_is_available
    (E : Type)
    (day : E)
    (needForRemedy onlyMaritalRemedy requiredByNeed : E → Prop)
    (need : needForRemedy day)
    (objectorsAssumption : onlyMaritalRemedy day)
    (necessity : ∀ d, needForRemedy d → onlyMaritalRemedy d → requiredByNeed d)
    : requiredByNeed day := necessity day need objectorsAssumption

/-- ST Suppl. 64.7. The distinction between hours and a day (objection 2). -/
theorem a_day_with_particular_hours_assigned_to_prayer_may_still_have_a_whole_day_requirement_of_readiness
    (E : Type)
    (hour : E)
    (appointedPrayerHour maintainReadiness : E → Prop)
    (outsideHour : ¬ appointedPrayerHour hour)
    (wholeDayObligation : maintainReadiness hour)
    : ¬ (∀ t, ¬ appointedPrayerHour t → ¬ maintainReadiness t) := fun h => h hour outsideHour wholeDayObligation

/-- ST Suppl. 64.7. What place and time have in common (contrary argument 1). -/
theorem the_analogy_of_sacred_time_and_place_depends_on_their_common_dedication
    (E : Type)
    (place feast : E)
    (dedicated incompatibleWithUse : E → Prop)
    (sacredPlace : dedicated place)
    (sacredPeriod : dedicated feast)
    (commonRule : ∀ x, dedicated x → incompatibleWithUse x)
    : incompatibleWithUse place ∧ incompatibleWithUse feast := ⟨commonRule place sacredPlace, commonRule feast sacredPeriod⟩

/-- ST Suppl. 64.7. Prayer as an alternative in the source (reply 1). -/
theorem one_other_available_remedy_defeats_the_claim_that_the_proposed_remedy_is_indispensable
    (E : Type)
    (prayer proposed : E)
    (availableRemedy : E → Prop)
    (prayerAvailable : availableRemedy prayer)
    (distinct : prayer ≠ proposed)
    : ¬ (∀ x, availableRemedy x → x = proposed) := fun h => distinct (h prayer prayerAvailable)

/-- ST Suppl. 64.7. The second reply and the Leonine ordinal (reply 2). -/
theorem readiness_throughout_the_dedicated_day_coexists_with_the_absence_of_an_obligation_to_pray_at_every_hour
    (E : Type)
    (hour : E)
    (onFeast prayNow stayReady : E → Prop)
    (day : onFeast hour)
    (offSchedule : ¬ prayNow hour)
    (readiness : ∀ x, onFeast x → stayReady x)
    : stayReady hour ∧ ¬ prayNow hour := ⟨readiness hour day, offSchedule⟩

/-- ST Suppl. 64.8. The narrative in Gregory’s Dialogues (objection 1). -/
theorem an_adverse_event_in_a_narrative_does_not_identify_which_prior_action_the_author_considers_its_moral_cause
    (E : Type)
    (earlier later : E)
    (responsibleForReportedPenalty : E → Prop)
    (authorIdentifiesLater : responsibleForReportedPenalty later)
    (authorExcludesEarlier : ¬ responsibleForReportedPenalty earlier)
    : earlier ≠ later := fun h => authorExcludesEarlier (h ▸ authorIdentifiesLater)

/-- ST Suppl. 64.8. The command before Sinai (objection 2). -/
theorem the_argument_from_sinai_needs_a_premise_transferring_a_specific_old_law_precept_to_the_later_occasion
    (E : Type)
    (oldOccasion newOccasion : E)
    (abstentionRequired : E → Prop)
    (atSinai : abstentionRequired oldOccasion)
    (assertedTransfer : abstentionRequired oldOccasion → abstentionRequired newOccasion)
    : abstentionRequired newOccasion := assertedTransfer atSinai

/-- ST Suppl. 64.8. A circumstance and a new moral species (contrary argument 1). -/
theorem a_circumstance_which_does_not_change_the_moral_species_cannot_alone_turn_the_venial_case_into_a_mortal_one_under_the_sources_criterion
    (E : Type)
    (time : E)
    (changesSpecies convertsVenialToMortal : E → Prop)
    (circumstanceOnly : ¬ changesSpecies time)
    (requiredChange : ∀ x, convertsVenialToMortal x → changesSpecies x)
    : ¬ convertsVenialToMortal time := fun h => circumstanceOnly (requiredChange time h)

/-- ST Suppl. 64.8. The action attributed to the woman (reply 1). -/
theorem the_sequence_of_two_acts_does_not_require_treating_the_first_as_the_one_against_conscience
    (E : Type)
    (earlier later : E)
    (againstConscience : E → Prop)
    (moralDistinction : ¬ againstConscience earlier ∧ againstConscience later)
    : later ≠ earlier := fun h => moralDistinction.1 (h ▸ moralDistinction.2)

/-- ST Suppl. 64.8. What follows from the Exodus text (reply 2). -/
theorem a_precept_about_bodily_purity_in_the_older_law_can_evidence_fittingness_without_imposing_the_same_obligation_in_the_new
    (E : Type)
    (observance : E)
    (olderPrecept fitting laterPrecept : E → Prop)
    (firstLaw : olderPrecept observance)
    (limitedTransfer : fitting observance ∧ ¬ laterPrecept observance)
    : (olderPrecept observance ∧ fitting observance) ∧ ¬ laterPrecept observance := ⟨⟨firstLaw, limitedTransfer.1⟩, limitedTransfer.2⟩

/-- ST Suppl. 64.9. Different intentions under Romans 1 (objection 1). -/
theorem a_principle_about_consent_to_anothers_fault_does_not_establish_that_every_response_approves_the_requesters_intention
    (E : Type)
    (person : E)
    (actuallyAssents sharesFault : E → Prop)
    (objectorsAssumption : actuallyAssents person)
    (readingOfRomans : ∀ x, actuallyAssents x → sharesFault x)
    : sharesFault person := readingOfRomans person objectorsAssumption

/-- ST Suppl. 64.9. Two kinds of scheduled obligation (objection 2). -/
theorem the_analogy_with_a_fixed_hour_of_service_requires_that_the_time_of_prayer_be_equally_irreplaceable
    (E : Type)
    (prayer specialService : E)
    (sameHourIndispensable : E → Prop)
    (serviceSlot : sameHourIndispensable specialService)
    (allegedAnalogy : sameHourIndispensable specialService → sameHourIndispensable prayer)
    : sameHourIndispensable prayer := allegedAnalogy serviceSlot

/-- ST Suppl. 64.9. The common agreement in First Corinthians (contrary argument 1). -/
theorem the_pauline_condition_for_a_joint_suspension_excludes_a_suspension_based_solely_on_the_date
    (E : Type)
    (feast : E)
    (jointlyAgreed suspensionAuthorized : E → Prop)
    (noAgreement : ¬ jointlyAgreed feast)
    (condition : ∀ x, suspensionAuthorized x → jointlyAgreed x)
    : ¬ suspensionAuthorized feast := fun h => noAgreement (condition feast h)

/-- ST Suppl. 64.9. The respondent’s intention (reply 1). -/
theorem undergoing_an_act_unwillingly_is_insufficient_for_attributing_assent_to_anothers_purpose
    (E : Type)
    (person : E)
    (willing assentsToPurpose : E → Prop)
    (unwilling : ¬ willing person)
    (requirement : ∀ x, assentsToPurpose x → willing x)
    : ¬ assentsToPurpose person := fun h => unwilling (requirement person h)

/-- ST Suppl. 64.9. A compensating hour (reply 2). -/
theorem an_obligation_to_pray_during_a_period_can_be_satisfied_at_a_distinct_later_hour_on_the_assumed_rule_of_compensation
    (E : Type)
    (firstHour laterHour : E)
    (fulfillsPrayerObligation : E → Prop)
    (differentHours : firstHour ≠ laterHour)
    (opportunity : fulfillsPrayerObligation laterHour)
    : ∃ t, t ≠ firstHour ∧ fulfillsPrayerObligation t := ⟨laterHour, fun h => differentHours h.symm, opportunity⟩

end Aquinas.Supplement
