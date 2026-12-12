import Scholasticism.Aquinas.TertiaEucharisticCelebration

namespace Aquinas.Tertia

/-- ST III.84.1. Two agents and two signified realities. -/
theorem the_acts_of_the_penitent_and_the_minister_express_two_distinct_sacred_realities
    (E F : Type)
    (confession absolution : E)
    (conversion forgiveness : F)
    (signifies : E → F → Prop)
    (penitent : signifies confession conversion)
    (priest : signifies absolution forgiveness)
    (distinction : conversion ≠ forgiveness)
    : ∃ x y, signifies confession x ∧ signifies absolution y ∧ x ≠ y := ⟨conversion, forgiveness, penitent, priest, distinction⟩

/-- ST III.84.2. Proximate and remote matter. -/
theorem the_sin_toward_which_penance_is_directed_is_distinct_from_the_act_employed_as_its_matter
    (E : Type)
    (fault detestation : E)
    (directedAgainst : E → E → Prop)
    (employsAsMatter toBeUndone : E → Prop)
    (act : employsAsMatter detestation)
    (objectOfAct : directedAgainst detestation fault)
    (endOfAct : toBeUndone fault)
    : ∃ x y, employsAsMatter x ∧ directedAgainst x y ∧ toBeUndone y := ⟨detestation, fault, act, objectOfAct, endOfAct⟩

/-- ST III.84.3. The form of absolution. -/
theorem words_signifying_judicial_release_fit_a_sacrament_ordered_to_remission
    (E F : Type)
    (absolutionFormula : E)
    (release : F)
    (signifies : E → F → Prop)
    (bringsAbout : F → Prop)
    (suitedAsForm : E → Prop)
    (meaning : signifies absolutionFormula release)
    (effectOfSacrament : bringsAbout release)
    (correspondence : ∀ x y, signifies x y → bringsAbout y → suitedAsForm x)
    : suitedAsForm absolutionFormula := correspondence absolutionFormula release meaning effectOfSacrament

/-- ST III.84.4. Imposition of hands. -/
theorem a_gesture_denoting_a_fuller_gift_is_not_made_necessary_by_simple_remission
    (E : Type)
    (penance : E)
    (requiresImposition requiresFullerSign : E → Prop)
    (remissionAlone : ¬ requiresFullerSign penance)
    (gesture : ∀ x, requiresImposition x → requiresFullerSign x)
    : ¬ requiresImposition penance := fun h => remissionAlone (gesture penance h)

/-- ST III.84.5. Hypothetical necessity of a remedy. -/
theorem a_remedy_can_be_necessary_under_a_condition_without_being_unconditionally_necessary
    (E : Type)
    (fallen preserved : E)
    (seriousFault needsPenance : E → Prop)
    (afterFall : seriousFault fallen)
    (remedy : ∀ x, seriousFault x → needsPenance x)
    (integrity : ¬ needsPenance preserved)
    : needsPenance fallen ∧ ¬ (∀ x, needsPenance x) := ⟨remedy fallen afterFall, fun h => integrity (h preserved)⟩

/-- ST III.84.6. The second plank after shipwreck. -/
theorem spiritual_generation_and_a_remedy_after_a_fall_have_different_conditions_of_need
    (E : Type)
    (intact : E)
    (needsGeneration hasFallen needsRestoration : E → Prop)
    (beginning : needsGeneration intact)
    (integrity : ¬ hasFallen intact)
    (dependence : ∀ x, needsRestoration x → hasFallen x)
    : needsGeneration intact ∧ ¬ needsRestoration intact := ⟨beginning, fun h => integrity (dependence intact h)⟩

/-- ST III.84.7. Institution in the New Law. -/
theorem natural_repentance_can_precede_the_institution_of_its_sacramental_form
    (E : Type)
    (earlierAct : E)
    (naturalRepentance prescribedSacramentalForm : E → Prop)
    (reason : naturalRepentance earlierAct)
    (temporalOrder : ¬ prescribedSacramentalForm earlierAct)
    : ¬ (∀ x, naturalRepentance x → prescribedSacramentalForm x) := fun h => temporalOrder (h earlierAct reason)

/-- ST III.84.8. Interior and exterior duration. -/
theorem ending_a_finite_satisfaction_is_compatible_with_continuing_to_reject_the_fault
    (E : Type)
    (laterDay : E)
    (stillRejectsFault hasCompletedSatisfaction owesFurtherPerformance : E → Prop)
    (interior : stillRejectsFault laterDay)
    (finished : hasCompletedSatisfaction laterDay)
    (specifiedMeasure : ∀ x, hasCompletedSatisfaction x → ¬ owesFurtherPerformance x)
    : stillRejectsFault laterDay ∧ ¬ owesFurtherPerformance laterDay := ⟨interior, specifiedMeasure laterDay finished⟩

/-- ST III.84.9. Habit and act of repentance. -/
theorem continuous_habitual_disapproval_does_not_require_an_uninterrupted_conscious_act
    (E : Type)
    (interval : E)
    (habitualDisapproval presentlyThinkingOfFault attendingElsewhere : E → Prop)
    (intention : habitualDisapproval interval)
    (otherDuty : attendingElsewhere interval)
    (limitedAttention : ∀ t, attendingElsewhere t → ¬ presentlyThinkingOfFault t)
    : ∃ t, habitualDisapproval t ∧ ¬ presentlyThinkingOfFault t := ⟨interval, intention, limitedAttention interval otherDuty⟩

/-- ST III.84.10. The repeatability of penance. -/
theorem a_later_fall_does_not_by_itself_disprove_an_earlier_sincere_purpose
    (E : Type)
    (first second : E)
    (timeOf : E → Nat)
    (sincerelyRepents subsequentlyFalls accessibleToMercy : E → Prop)
    (earlier : timeOf first < timeOf second)
    (intention : sincerelyRepents first)
    (relapse : subsequentlyFalls second)
    (promise : ∀ x, subsequentlyFalls x → accessibleToMercy x)
    : sincerelyRepents first ∧ accessibleToMercy second ∧ timeOf first ≠ timeOf second := ⟨intention, promise second relapse, Nat.ne_of_lt earlier⟩

/-- ST III.85.1. Penance as a virtuous act. -/
theorem sorrow_for_a_past_act_can_be_voluntarily_ordered_to_its_amendment
    (E : Type)
    (actOfPenance : E)
    (sorrowsForFault intendsAmendment conformsToReason virtuousAct : E → Prop)
    (sorrow : sorrowsForFault actOfPenance)
    (purpose : intendsAmendment actOfPenance)
    (measure : ∀ x, sorrowsForFault x → intendsAmendment x → conformsToReason x)
    (virtue : ∀ x, conformsToReason x → virtuousAct x)
    : virtuousAct actOfPenance := virtue actOfPenance (measure actOfPenance sorrow purpose)

/-- ST III.85.2. The special object of penance. -/
theorem a_distinct_formal_object_can_distinguish_the_habit_of_penance
    (E F : Type)
    (penance otherHabit : E)
    (formalObject : E → F)
    (distinctRatio : formalObject penance ≠ formalObject otherHabit)
    : penance ≠ otherHabit := fun h => distinctRatio (congrArg formalObject h)

/-- ST III.85.3. Penance as a part of justice. -/
theorem reparation_to_an_offended_party_places_penance_within_the_domain_of_justice
    (E : Type)
    (actOfPenance : E)
    (repairsOffense aimsAtRecompense belongsToJustice : E → Prop)
    (amendment : repairsOffense actOfPenance)
    (relational : ∀ x, repairsOffense x → aimsAtRecompense x)
    (justice : ∀ x, aimsAtRecompense x → belongsToJustice x)
    : belongsToJustice actOfPenance := justice actOfPenance (relational actOfPenance amendment)

/-- ST III.85.4. The subject of the virtue. -/
theorem the_power_which_can_choose_amendment_is_the_subject_of_penance_as_virtue
    (E : Type)
    (will sensitiveAppetite : E)
    (canChooseAmendment seatOfPenitentialVirtue : E → Prop)
    (choice : canChooseAmendment will)
    (distinction : ¬ canChooseAmendment sensitiveAppetite)
    (subjectRule : ∀ x, seatOfPenitentialVirtue x ↔ canChooseAmendment x)
    : seatOfPenitentialVirtue will ∧ ¬ seatOfPenitentialVirtue sensitiveAppetite := ⟨(subjectRule will).mpr choice, fun h => distinction ((subjectRule sensitiveAppetite).mp h)⟩

/-- ST III.85.5. Fear, hope and charity in conversion. -/
theorem initial_servile_fear_can_precede_the_filial_fear_immediately_ordered_to_reparation
    (servile hope charity filial amendment : Nat)
    (first : servile < hope)
    (second : hope < charity)
    (third : charity < filial)
    (immediate : filial < amendment)
    : servile < filial ∧ charity < amendment := ⟨Nat.lt_trans first (Nat.lt_trans second third), Nat.lt_trans third immediate⟩

/-- ST III.85.6. Priority among the virtues. -/
theorem simultaneity_in_justification_does_not_exclude_an_order_of_explanation
    (E : Type)
    (love penance : E)
    (occursAt dependsOnPrior : E → Nat)
    (simultaneous : occursAt love = occursAt penance)
    (explanatory : dependsOnPrior love < dependsOnPrior penance)
    : occursAt love = occursAt penance ∧ love ≠ penance := ⟨simultaneous, fun h => Nat.ne_of_lt explanatory (congrArg dependsOnPrior h)⟩

end Aquinas.Tertia
