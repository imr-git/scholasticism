import Scholasticism.Aquinas.FromTheCommonCauseToTheIndividualRecipient
import Scholasticism.Aquinas.MoralHabitCauses
import Scholasticism.Aquinas.MoralGraceDivisions
import Scholasticism.Aquinas.MoralPenalDebt
import Scholasticism.Aquinas.UndividedPardonAndPartialAmendment

namespace Aquinas.TheGroundsOfLiabilityAndTheRemnantsOfHabit

/-- III.86.4, arg. 1. The causal maxim presupposes a present necessary cause. The article will distinguish the grounds of eternal liability and of a temporal penalty. -/
theorem the_removal_of_guilt_entails_the_removal_of_every_liability_if_guilt_is_the_necessary_present_cause_of_each
    {P D : Type}
    (person : P)
    (guilty : P → Prop)
    (due : P → D → Prop)
    (remission : ¬ guilty person)
    (continuingCause : ∀ p d, due p d → guilty p) :
    ∀ d, ¬ due person d := fun d debt => remission (continuingCause person d debt)

/-- III.86.4, ad 1. The reply distinguishes the formal aversion from material disorder regarding a created good. Loss of the formal ground removes the specific character. A remaining material imbalance accounts for a temporal debt. -/
theorem removing_the_formal_aversion_abolishes_the_species_of_mortal_fault_while_a_material_disorder_can_leave_a_temporal_debt
    {P : Type}
    (person : P)
    (averted mortalFault disordered temporalDebt : P → Prop)
    (reunion : ¬ averted person)
    (form : ∀ p, mortalFault p → averted p)
    (remains : disordered person)
    (material : ∀ p, disordered p → temporalDebt p) :
    (¬ mortalFault person ∧ temporalDebt person) ∧ ¬ (∀ p, temporalDebt p → mortalFault p) := by
  have n : ¬ mortalFault person := fun h => reunion (form _ h)
  have t := material _ remains
  exact ⟨⟨n,t⟩,fun all => n (all _ t)⟩

/-- III.86.4, arg. 2. The objection adds an inference about timing to the greater efficacy of Christ’s gift in Romans 5. If the stronger remedy removes both effects at one time, their two times of removal coincide. -/
theorem the_simultaneity_of_fault_and_debt_at_the_fall_carries_over_to_pardon_only_under_a_premise_about_the_timing_of_the_gift
    {T : Type}
    (fall incursGuilt incursDebt remitsGuilt remitsDebt : T)
    (simultaneous : incursGuilt = fall ∧ incursDebt = fall)
    (transfer : incursGuilt = incursDebt → remitsGuilt = remitsDebt) :
    remitsGuilt = remitsDebt := transfer (simultaneous.1.trans simultaneous.2.symm)

/-- III.86.4, ad 2. I–II.111.2 distinguishes operative and cooperative grace by effects. In penance the first removes guilt and eternal liability, while a patient human act under grace enters the account of the second. -/
theorem one_grace_can_restore_the_person_and_support_the_subsequent_free_work_by_which_a_temporal_penalty_is_discharged
    {G T : Type}
    (grace : G)
    (firstAct laterAct : T)
    (heals supportsFreeWork operative cooperative : G → Prop)
    (clearsGuilt clearsTemporal : G → T → Prop)
    (effects : heals grace ∧ supportsFreeWork grace)
    (first : ∀ g, heals g → operative g)
    (second : ∀ g, supportsFreeWork g → cooperative g)
    (justification : ∀ g, operative g → clearsGuilt g firstAct)
    (satisfaction : ∀ g, cooperative g → clearsTemporal g laterAct) :
    (operative grace ∧ cooperative grace) ∧ clearsGuilt grace firstAct ∧ clearsTemporal grace laterAct := by
  have h := Aquinas.MoralGraceDivisions.one_habitual_gift_can_operate_and_cooperate_under_different_effects heals supportsFreeWork operative cooperative grace effects first second
  exact ⟨h,justification _ h.1,satisfaction _ h.2⟩

/-- III.86.4, arg. 3. Romans 3 grounds remission in the Passion. The objection moves from the sufficiency of the universal cause to immediate full discharge in the recipient. The reply distinguishes modes of participation. -/
theorem sufficient_satisfaction_for_every_penalty_would_entail_immediate_discharge_only_if_every_recipient_participated_fully_at_first
    {D : Type}
    (sufficient dischargedAtFirst : D → Prop)
    (passion : ∀ d, sufficient d)
    (fullApplication : ∀ d, sufficient d → dischargedAtFirst d) :
    ∀ d, dischargedAtFirst d := fun d => fullApplication _ (passion d)

/-- III.86.4, ad 3. The distinction in III.49.3 between baptism and subsequent acts of penance supports the two accounts of participation. The first act of penitence can remove guilt before all its acts are complete. -/
theorem the_same_passion_can_be_fully_applied_in_baptism_and_applied_according_to_the_penitents_acts_after_a_later_fault
    {T : Type}
    (initial later : T)
    (baptism penance allDischarged guiltRemoved : T → Prop)
    (initialRite : baptism initial)
    (laterFault : initial ≠ later)
    (singular : ∀ a b, baptism a → baptism b → a = b)
    (laterPenance : penance later)
    (regeneration : ∀ t, baptism t → allDischarged t)
    (beginning : ∀ t, penance t → guiltRemoved t)
    (incomplete : ¬ allDischarged later) :
    allDischarged initial ∧ (¬ baptism later ∧ guiltRemoved later ∧ ¬ allDischarged later) := by
  have h := Aquinas.FromTheCommonCauseToTheIndividualRecipient.a_single_baptism_and_a_subsequent_fault_distinguish_two_ways_of_participating_in_satisfaction initial later baptism penance initialRite laterFault singular laterPenance
  exact ⟨regeneration _ h.1.1,h.1.2,beginning _ h.2,incomplete⟩

/-- III.86.4, s. c.. Second Samuel 12 pronounces pardon of David’s offense and announces the death of the child. Aquinas reads the latter as a remaining consequence of David’s fault. The two subjects of the statements are kept distinct. -/
theorem nathans_two_announcements_put_the_pardon_of_david_and_a_remaining_temporal_consequence_in_the_same_case
    {P : Type}
    (david child : P)
    (pardon dies : P → Prop)
    (consequenceFor : P → P → Prop)
    (nathan : pardon david ∧ ¬ dies david)
    (childDies : dies child)
    (interpretation : dies child → consequenceFor child david) :
    (pardon david ∧ consequenceFor child david) ∧ david ≠ child := ⟨⟨nathan.1,interpretation childDies⟩,fun eq => nathan.2 (eq ▸ childDies)⟩

/-- III.86.4, co.. I–II.87.6 explains why a person reconciled to God can still owe satisfaction. The determination distinguishes a debt grounded in aversion from the eternal good and a possible debt of repair from finite disorder. -/
theorem ending_aversion_cancels_eternal_liability_without_equating_it_to_the_debt_from_a_remaining_finite_disorder
    {P : Type}
    (person : P)
    (reconciled guilt restitutionDue satisfies eternal : P → Prop)
    (returnToGod : reconciled person)
    (remission : ∀ p, reconciled p → ¬ guilt p)
    (disorder : restitutionDue person)
    (justice : ∀ p, restitutionDue p → satisfies p)
    (eternalGround : ∀ p, eternal p → guilt p) :
    ¬ eternal person ∧ satisfies person ∧ ¬ guilt person := by
  have h := Aquinas.MoralPenalDebt.forgiveness_can_leave_a_debt_of_satisfaction reconciled guilt restitutionDue satisfies person returnToGod remission disorder justice
  exact ⟨fun e => h.1 (eternalGround _ e),h.2,h.1⟩

/-- III.86.5, arg. 1. The objection invokes the book on true and false penance. To generalize from a whole healing to the immediate removal of every trace, it needs identity of wholeness with instantaneous completeness. -/
theorem the_sabbath_healing_of_the_whole_person_would_exclude_every_lingering_disposition_if_wholeness_were_necessarily_immediate
    {P : Type}
    (patient : P)
    (healedWhole clearAtFirst traceAtFirst : P → Prop)
    (whole : healedWhole patient)
    (immediate : ∀ p, healedWhole p → clearAtFirst p)
    (clear : ∀ p, clearAtFirst p → ¬ traceAtFirst p) :
    ¬ traceAtFirst patient := clear _ (immediate _ whole)

/-- III.86.5, ad 1. Luke 4 and Mark 8 exhibit two modes of complete healing. Aquinas extends the distinction to the measure of a person’s conversion, interpreting the woman of Luke 7 as an instance of immediate completeness. -/
theorem the_immediate_recovery_of_peters_mother_in_law_and_the_gradual_recovery_of_the_blind_man_distinguish_completeness_from_speed
    {P : Type}
    (woman blind : P)
    (complete earlyClear : P → Prop)
    (luke : complete woman ∧ earlyClear woman)
    (mark : complete blind ∧ ¬ earlyClear blind) :
    (∃ p, complete p ∧ earlyClear p) ∧ (∃ p, complete p ∧ ¬ earlyClear p) ∧ ¬ (∀ p, complete p → earlyClear p) := ⟨⟨woman,luke⟩,⟨blind,mark⟩,fun all => mark.2 (all _ mark.1)⟩

/-- III.86.5, arg. 2. The objection appeals to Dionysius on the borrowed efficacy of evil. Its comparison of times also presupposes that all the acquired infection was produced at once. -/
theorem the_superiority_of_good_reaches_the_time_of_every_effect_only_if_the_harm_itself_was_fully_incurred_in_one_act
    {A : Type}
    (initialAct : A)
    (infectsFully curesFully : A → Prop)
    (infection : infectsFully initialAct)
    (timing : ∀ a, infectsFully a → curesFully a) :
    curesFully initialAct := timing _ infection

/-- III.86.5, ad 2. Aquinas distinguishes a weak disposition from one strengthened by repetition. The same mechanism of disposition under repeated acts was modeled in I–II.51.2. -/
theorem one_act_and_many_repetitions_can_induce_different_strengths_of_a_disposition
    {P : Type}
    (practiced novice : P)
    (moved repeated disposed stableHabit : P → Prop)
    (motion : moved practiced)
    (practice : repeated practiced)
    (action : ∀ p, moved p → repeated p → disposed p)
    (quality : ∀ p, disposed p → repeated p → stableHabit p)
    (initial : disposed novice ∧ ¬ stableHabit novice) :
    (stableHabit practiced ∧ disposed novice ∧ ¬ stableHabit novice) ∧ practiced ≠ novice := by
  have h := Aquinas.MoralHabitCauses.repeated_acts_dispose_the_recipient moved repeated disposed stableHabit practiced motion practice action quality
  exact ⟨⟨h,initial⟩,fun eq => initial.2 (eq ▸ h)⟩

/-- III.86.5, arg. 3. Aquinas’s objector observes that good exercise removes contrary dispositions. The proposed comparison with a single divine effect needs a temporal premise about the whole course of practice. -/
theorem a_transfer_from_human_practice_to_divine_remission_requires_that_the_effect_of_a_course_of_practice_be_present_at_its_beginning
    {T : Type}
    (beginning completion : T)
    (freeOfTraces : T → Prop)
    (practice : freeOfTraces completion)
    (sameMeasure : freeOfTraces completion → freeOfTraces beginning) :
    freeOfTraces beginning := sameMeasure practice

/-- III.86.5, ad 3. Aristotle’s Categories explains how a small initial improvement can make further improvement easier. I–II.51.3 supplies the distinction between a particular performance and a settled appetite. Aquinas separately allows grace to heal in one or several acts. -/
theorem progress_from_one_good_exercise_can_fall_short_of_the_acquired_virtue_to_which_later_exercise_contributes
    {A : Type}
    (firstAct : A)
    (single settlesAll acquired improves : A → Prop)
    (occasion : single firstAct)
    (otherChoices : ∀ x, single x → ¬ settlesAll x)
    (habit : ∀ x, acquired x → settlesAll x)
    (progress : improves firstAct) :
    (improves firstAct ∧ ¬ acquired firstAct) ∧ ¬ (∀ a, improves a → acquired a) := by
  have n := Aquinas.MoralHabitCauses.one_act_does_not_form_moral_virtue single settlesAll acquired firstAct occasion otherChoices habit
  exact ⟨⟨progress,n⟩,fun all => n (all _ progress)⟩

/-- III.86.5, s. c.. The first sight in Mark 8 suffices to perceive moving figures, which the man takes for trees. Only afterward does he see all clearly. The use of the sequence in penance is Aquinas’s figurative interpretation. -/
theorem the_two_stages_of_sight_in_mark_eight_supply_a_figure_of_restored_spiritual_vision_before_complete_recovery
    {T : Type}
    (firstSight fullSight : T)
    (sees seesClearly : T → Prop)
    (first : sees firstSight ∧ ¬ seesClearly firstSight)
    (last : seesClearly fullSight) :
    (sees firstSight ∧ ¬ seesClearly firstSight) ∧ firstSight ≠ fullSight := ⟨first,fun eq => first.2 (eq ▸ last)⟩

/-- III.86.5, co.. Grace ends aversion from God. A disposition previously generated by an effect on the appetite can remain in weakened form. The source compares the surviving inclination after baptism. -/
theorem a_disposition_from_previous_acts_can_remain_after_pardon_without_governing_the_newly_reconciled_person
    {P : Type}
    (person : P)
    (reunited turnedAway formedTrace weakened dominates : P → Prop)
    (conversion : reunited person)
    (direction : ∀ p, reunited p → ¬ turnedAway p)
    (remains : formedTrace person)
    (weakness : ∀ p, reunited p → formedTrace p → weakened p)
    (government : ∀ p, weakened p → ¬ dominates p) :
    ¬ turnedAway person ∧ formedTrace person ∧ weakened person ∧ ¬ dominates person := by
  have w := weakness _ conversion remains
  exact ⟨direction _ conversion,remains,w,government _ w⟩

end Aquinas.TheGroundsOfLiabilityAndTheRemnantsOfHabit
