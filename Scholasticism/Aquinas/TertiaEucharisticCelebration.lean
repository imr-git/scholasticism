import Scholasticism.Aquinas.TertiaEucharisticParticipation

namespace Aquinas.Tertia

/-- ST III.82.1. The speaker of the words of institution. -/
theorem speaking_in_christs_person_presupposes_the_power_conferred_in_priestly_ordination
    (E : Type)
    (minister : E)
    (consecrates speaksForChrist ordainedPriest : E → Prop)
    (act : consecrates minister)
    (institution : ∀ x, consecrates x → speaksForChrist x)
    (office : ∀ x, speaksForChrist x → ordainedPriest x)
    : ordainedPriest minister := office minister (institution minister act)

/-- ST III.82.2. Concelebration and the unity of consecration. -/
theorem many_concelebrants_can_direct_their_acts_to_one_instant
    (E F : Type)
    (first second : E)
    (instant : F)
    (intendedInstant : E → F)
    (distinctMinisters : first ≠ second)
    (firstIntention : intendedInstant first = instant)
    (secondIntention : intendedInstant second = instant)
    : first ≠ second ∧ intendedInstant first = intendedInstant second := ⟨distinctMinisters, firstIntention.trans secondIntention.symm⟩

/-- ST III.82.3. Ordinary distribution and necessity. -/
theorem emergency_contact_is_compatible_with_the_ordinary_reservation_of_distribution
    (E : Type)
    (rescue : E)
    (requiredToPreventLoss ordinaryDistribution mayTouch : E → Prop)
    (fall : requiredToPreventLoss rescue)
    (exceptionalCase : ¬ ordinaryDistribution rescue)
    (necessity : ∀ x, requiredToPreventLoss x → mayTouch x)
    : ∃ x, mayTouch x ∧ ¬ ordinaryDistribution x := ⟨rescue, necessity rescue fall, exceptionalCase⟩

/-- ST III.82.4. The celebrant’s communion. -/
theorem the_celebrant_is_to_participate_in_the_offering_he_makes
    (E : Type)
    (celebrant : E)
    (consecrates offers calledToParticipate mustReceive : E → Prop)
    (celebration : consecrates celebrant)
    (sacrifice : ∀ x, consecrates x → offers x)
    (participation : ∀ x, offers x → calledToParticipate x)
    (ritual : ∀ x, calledToParticipate x → mustReceive x)
    : mustReceive celebrant := ritual celebrant (participation celebrant (sacrifice celebrant celebration))

/-- ST III.82.5. Principal and instrumental agency. -/
theorem a_ministers_moral_fault_does_not_remove_the_principal_agents_capacity_to_act_through_him
    (E : Type)
    (priest : E)
    (sinful retainsMinistry canConsecrate : E → Prop)
    (fault : sinful priest)
    (standing : retainsMinistry priest)
    (instrumentality : ∀ x, retainsMinistry x → canConsecrate x)
    : ¬ (∀ x, sinful x → ¬ canConsecrate x) := fun h => h priest fault (instrumentality priest standing)

/-- ST III.82.6. Three sources of efficacy considered in the Mass. -/
theorem equal_sacramental_value_can_coexist_with_unequal_personal_devotion
    (E : Type)
    (first second : E)
    (sacramentalValue personalDevotion : E → Nat)
    (sameSacrament : sacramentalValue first = sacramentalValue second)
    (unequalDevotion : personalDevotion first < personalDevotion second)
    : ¬ (∀ x y, sacramentalValue x = sacramentalValue y → personalDevotion x = personalDevotion y) := fun h => Nat.ne_of_lt unequalDevotion (h first second sameSacrament)

/-- ST III.82.7. Power and its rightful use. -/
theorem loss_of_communion_can_remove_permission_while_leaving_a_sacramental_power
    (E : Type)
    (minister : E)
    (receivedOrders separated mayExercise retainsPower : E → Prop)
    (ordination : receivedOrders minister)
    (division : separated minister)
    (characterRule : ∀ x, receivedOrders x → retainsPower x)
    (discipline : ∀ x, separated x → ¬ mayExercise x)
    : retainsPower minister ∧ ¬ mayExercise minister := ⟨characterRule minister ordination, discipline minister division⟩

/-- ST III.82.8. Degradation and character. -/
theorem an_indelible_character_survives_a_punitive_removal_from_office
    (E : Type)
    (priest : E)
    (markedBefore markedAfter holdsOfficeAfter canConsecrate : E → Prop)
    (orders : markedBefore priest)
    (permanence : ∀ x, markedBefore x → markedAfter x)
    (penalty : ¬ holdsOfficeAfter priest)
    (characterRule : ∀ x, markedAfter x → canConsecrate x)
    : canConsecrate priest ∧ ¬ holdsOfficeAfter priest := ⟨characterRule priest (permanence priest orders), penalty⟩

/-- ST III.82.9. Knowledge of a minister’s fault. -/
theorem private_suspicion_cannot_establish_the_public_prohibition_of_communion_with_a_minister
    (E : Type)
    (minister : E)
    (suspected publiclyCondemned forbiddenToAssist : E → Prop)
    (suspicion : suspected minister)
    (hidden : ¬ publiclyCondemned minister)
    (publicOrder : ∀ x, forbiddenToAssist x → publiclyCondemned x)
    : suspected minister ∧ ¬ forbiddenToAssist minister := ⟨suspicion, fun h => hidden (publicOrder minister h)⟩

/-- ST III.82.10. The priest’s obligation to celebrate. -/
theorem an_office_ordered_to_worship_precludes_a_permanent_voluntary_refusal_of_its_act
    (E : Type)
    (priest : E)
    (canCelebrate owesSomeCelebration resolvesNeverToCelebrate dischargesDuty : E → Prop)
    (capacity : canCelebrate priest)
    (office : ∀ x, canCelebrate x → owesSomeCelebration x)
    (refusal : resolvesNeverToCelebrate priest)
    (incompatibility : ∀ x, owesSomeCelebration x → resolvesNeverToCelebrate x → ¬ dischargesDuty x)
    : ¬ dischargesDuty priest := incompatibility priest (office priest capacity) refusal

/-- ST III.83.1. Calling the celebration a sacrifice. -/
theorem representation_and_application_supply_distinct_grounds_for_sacrificial_predication
    (E : Type)
    (eucharist ancientSign : E)
    (representsPassion appliesItsFruit : E → Prop)
    (memorial : representsPassion eucharist)
    (efficacy : appliesItsFruit eucharist)
    (figure : representsPassion ancientSign)
    (limit : ¬ appliesItsFruit ancientSign)
    : (∃ x, representsPassion x ∧ appliesItsFruit x) ∧ (∃ y, representsPassion y ∧ ¬ appliesItsFruit y) := ⟨⟨eucharist, memorial, efficacy⟩, ⟨ancientSign, figure, limit⟩⟩

/-- ST III.83.2. Frequency and hour. -/
theorem daily_celebration_can_be_grounded_in_a_daily_need_while_hour_of_day_commemorates_the_passion
    (E F : Type)
    (day : E)
    (hour : F)
    (needsRemedy fitsCelebration : E → Prop)
    (recallsPassion fitsSolemnHour : F → Prop)
    (need : needsRemedy day)
    (medicine : ∀ d, needsRemedy d → fitsCelebration d)
    (timeOfPassion : recallsPassion hour)
    (observance : ∀ t, recallsPassion t → fitsSolemnHour t)
    : fitsCelebration day ∧ fitsSolemnHour hour := ⟨medicine day need, observance hour timeOfPassion⟩

/-- ST III.83.3. Place, vessels and consecration. -/
theorem the_consecration_of_ritual_objects_can_signify_the_sanctification_of_the_faithful
    (E : Type)
    (vessel : E)
    (consecratedSetApart showsReverence figuresSanctification : E → Prop)
    (dedication : consecratedSetApart vessel)
    (reverence : ∀ x, consecratedSetApart x → showsReverence x)
    (representation : ∀ x, consecratedSetApart x → figuresSanctification x)
    : showsReverence vessel ∧ figuresSanctification vessel := ⟨reverence vessel dedication, representation vessel dedication⟩

/-- ST III.83.4. An order of preparation, instruction, offering and thanksgiving. -/
theorem preparation_and_instruction_precede_the_celebration_in_the_order_of_the_rite
    (preparation instruction celebration thanksgiving : Nat)
    (first : preparation < instruction)
    (second : instruction < celebration)
    (third : celebration < thanksgiving)
    : preparation < celebration ∧ instruction < thanksgiving := ⟨Nat.lt_trans first second, Nat.lt_trans second third⟩

/-- ST III.83.5. Signs by word and deed. -/
theorem a_liturgical_action_can_signify_the_passion_without_being_another_verbal_formula
    (E : Type)
    (gesture : E)
    (bodilyAction verbalFormula representsPassion : E → Prop)
    (rite : bodilyAction gesture)
    (distinction : ¬ verbalFormula gesture)
    (interpretation : representsPassion gesture)
    : ∃ x, bodilyAction x ∧ representsPassion x ∧ ¬ verbalFormula x := ⟨gesture, rite, interpretation, distinction⟩

/-- ST III.83.6. Prevention, remedy and penance. -/
theorem prevention_and_correction_address_different_times_relative_to_a_defect
    (warning defect remedy : Nat)
    (beforehand : warning < defect)
    (afterward : defect < remedy)
    : warning < remedy ∧ warning ≠ remedy := ⟨Nat.lt_trans beforehand afterward, Nat.ne_of_lt (Nat.lt_trans beforehand afterward)⟩

end Aquinas.Tertia
