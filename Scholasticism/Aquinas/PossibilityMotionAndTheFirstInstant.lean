import Scholasticism.Lombard.TrinitarianWitnessArguments
import Scholasticism.Lombard.CreationAndImpeccabilityArguments
import Scholasticism.Aquinas.TheCreatedPrinciplesPresupposedByNaturalGeneration

namespace Aquinas.Prima

/-- ST I. 46.1, arg. 1 What could have been before the world. -/
theorem assuming_that_prior_possibility_requires_informed_matter_places_the_world_before_its_beginning
    (Kind : Type)
    (beforeWorld : Kind)
    (possible matterPresent formedMatter worldPresent : Kind → Prop)
    (initial : possible beforeWorld ∧ ¬ worldPresent beforeWorld)
    (materialReading : ∀ t, possible t → matterPresent t)
    (matterHasForm : ∀ t, matterPresent t → formedMatter t)
    (world : ∀ t, formedMatter t → worldPresent t)
    : False := initial.2 (world _ (matterHasForm _ (materialReading _ initial.1)))

/-- ST I. 46.1, arg. 2 An incorruptible nature. -/
theorem projecting_an_incorruptibles_power_back_across_its_origin_requires_more_than_unending_persistence
    (Kind : Type)
    (presentPower existsAt worldAt : Kind → Prop)
    (unrestricted : ∀ t, presentPower t)
    (exercise : ∀ t, presentPower t → existsAt t)
    (contained : ∀ t, existsAt t → worldAt t)
    : (∀ t, worldAt t) ∧ ¬ (∃ t, ¬ worldAt t) := by
  have allTimes := fun t => contained t (exercise t (unrestricted t))
  exact ⟨allTimes,fun ⟨t,h⟩ => h (allTimes t)⟩

/-- ST I. 46.1, arg. 3 The ungenerated sky and ungenerated matter. -/
theorem ungenerated_matter_and_heaven_exclude_a_beginning_only_if_every_beginning_is_a_generation
    (Kind : Type)
    (matter heaven : Kind)
    (began generated : Kind → Prop)
    (authorities : ¬ generated matter ∧ ¬ generated heaven)
    (universal : ∀ x, began x → generated x)
    : (¬ began matter ∧ ¬ began heaven) ∧ ¬ (began matter ∨ began heaven) := by
  have m := fun h => authorities.1 (universal _ h)
  have s := fun h => authorities.2 (universal _ h)
  exact ⟨⟨m,s⟩,fun either => either.elim m s⟩

/-- ST I. 46.1, arg. 4 Where was the body of the world. -/
theorem an_argued_void_before_the_world_requires_an_already_existing_place_capable_of_receiving_its_body
    (Kind : Type)
    (site : Kind)
    (receptive occupied void : Kind → Prop)
    (siteData : receptive site ∧ ¬ occupied site)
    (definitionOfVoid : ∀ x, void x ↔ receptive x ∧ ¬ occupied x)
    (excluded : ∀ x, ¬ void x)
    : False := excluded _ ((definitionOfVoid _).2 siteData)

/-- ST I. 46.1, arg. 5 How a new motion would follow a change. -/
theorem if_every_new_motion_requires_an_earlier_motion_no_motion_can_be_first
    (Kind : Type)
    (firstMove : Kind)
    (motion : Kind → Prop)
    (before : Kind → Kind → Prop)
    (caseData : motion firstMove)
    (antecedent : ∀ x, motion x → (∃ y, motion y ∧ before y x))
    : (∃ y, motion y ∧ before y firstMove) ∧ ¬ (∀ y, motion y → ¬ before y firstMove) := by
  obtain ⟨y,k,p⟩ := antecedent _ caseData
  exact ⟨⟨y,k,p⟩,fun earliest => earliest _ k p⟩

/-- ST I. 46.1, arg. 6 The builder who waits until tomorrow. -/
theorem dividing_agents_into_natural_and_voluntary_yields_prior_change_only_if_waiting_also_requires_it
    (Kind : Type)
    (start : Kind)
    (natural voluntary alteration elapsed priorMotion : Kind → Prop)
    (cases : natural start ∨ voluntary start)
    (physical : ∀ x, natural x → alteration x)
    (decision : ∀ x, voluntary x → alteration x ∨ elapsed x)
    (alterationIsMotion : ∀ x, alteration x → priorMotion x)
    (timeCounts : ∀ x, elapsed x → priorMotion x)
    : priorMotion start ∧ (alteration start ∨ elapsed start) := by
  have reasons : alteration start ∨ elapsed start := cases.elim (fun n => Or.inl (physical _ n)) (decision _)
  exact ⟨reasons.elim (alterationIsMotion _) (timeCounts _),reasons⟩

/-- ST I. 46.1, arg. 7 An instant as both end and beginning. -/
theorem a_now_that_always_ends_an_earlier_interval_and_starts_a_later_one_cannot_be_either_endpoint
    (Kind : Type)
    (instant : Kind)
    (before : Kind → Kind → Prop)
    (pastSide : ∀ t, ∃ e, before e t)
    (futureSide : ∀ t, ∃ l, before t l)
    : (∃ e, before e instant) ∧ (∃ l, before instant l) ∧ ¬ (∀ e, ¬ before e instant) := by
  obtain ⟨e,h⟩ := pastSide instant
  exact ⟨⟨e,h⟩,futureSide _,fun no => no _ h⟩

/-- ST I. 46.1, arg. 8 Priority in nature or duration. -/
theorem the_dilemma_of_natural_and_temporal_priority_depends_on_taking_every_priority_in_duration_as_cosmic_time
    (Kind : Type)
    (divinePriority : Kind)
    (naturalPriority durationPriority timeBefore worldWithoutBeginning : Kind → Prop)
    (cases : naturalPriority divinePriority ∨ durationPriority divinePriority)
    (coexistence : ∀ k, naturalPriority k → worldWithoutBeginning k)
    (measured : ∀ k, durationPriority k → timeBefore k)
    (noTime : ¬ timeBefore divinePriority)
    : worldWithoutBeginning divinePriority ∧ ¬ durationPriority divinePriority := by
  have no := fun h => noTime (measured _ h)
  exact ⟨cases.elim (coexistence _) (fun d => (no d).elim),no⟩

/-- ST I. 46.1, arg. 9 Goodness, wisdom and power as sufficient cause. -/
theorem three_sufficient_causal_respects_entail_an_always_present_world_only_on_an_additional_rule_of_coexistence
    (Kind : Type)
    (finalCause exemplaryCause efficientCause worldAt : Kind → Prop)
    (sufficiency : ∀ t, finalCause t ∧ exemplaryCause t ∧ efficientCause t)
    (coexistence : ∀ t, finalCause t → exemplaryCause t → efficientCause t → worldAt t)
    : (∀ t, worldAt t) ∧ ((∃ t, ¬ worldAt t) → ¬ (∀ t, finalCause t → exemplaryCause t → efficientCause t → worldAt t)) := by
  have allTimes := fun t => coexistence t (sufficiency t).1 (sufficiency t).2.1 (sufficiency t).2.2
  exact ⟨allTimes,fun ⟨t,absent⟩ law => absent (law t (sufficiency t).1 (sufficiency t).2.1 (sufficiency t).2.2)⟩

/-- ST I. 46.1, arg. 10 Eternal action and an eternal effect. -/
theorem identifying_the_agent_and_its_eternal_action_still_leaves_the_temporal_transfer_to_the_effect_to_be_proved
    (Kind : Type)
    (divineBeing action world : Kind)
    (eternal : Kind → Prop)
    (produces : Kind → Kind → Prop)
    (identity : action = divineBeing)
    (eternalBeing : eternal divineBeing)
    (effect : produces action world)
    : eternal action ∧ ((∀ x y, eternal x → produces x y → eternal y) → eternal world) := by
  have act := identity.symm ▸ eternalBeing
  exact ⟨act,fun transfer => transfer _ _ act effect⟩

/-- ST I. 46.1, s. c. Wisdom before the works. -/
theorem wisdoms_priority_to_all_created_things_excludes_counting_wisdom_among_those_things
    (Person : Type)
    (wisdom world : Person)
    (creature : Person → Prop)
    (prior : Person → Person → Prop)
    (works : ∀ x, creature x → prior wisdom x)
    (strict : ∀ x, ¬ prior x x)
    (createdWorld : creature world)
    : (prior wisdom world ∧ ¬ creature wisdom) ∧ wisdom ≠ world := by
  have uncreated := Lombard.priority_to_every_creature_excludes_being_a_creature wisdom creature prior works strict
  exact ⟨⟨works _ createdWorld,uncreated⟩,fun eq => uncreated (eq ▸ createdWorld)⟩

/-- ST I. 46.1, s. c. John’s prayer and the sense of possessing glory. -/
theorem predestination_of_christs_human_glory_is_compatible_with_the_persons_priority_to_the_world_and_a_later_reception_in_the_flesh
    (Kind : Type)
    (prior later : Kind)
    (personExists humanExists humanGlory : Kind → Prop)
    (decreed : Kind → Prop)
    (person : ∀ t, personExists t)
    (notYet : ¬ humanExists prior)
    (humanity : humanExists later)
    (requiresHumanity : ∀ t, humanGlory t → humanExists t)
    (promise : decreed prior ∧ humanGlory later)
    : (personExists prior ∧ decreed prior ∧ ¬ humanGlory prior) ∧ (personExists later ∧ humanGlory later) ∧ ¬ (∀ t, decreed t → humanGlory t) := by
  have modes := Lombard.the_man_who_begins_according_to_humanity_can_preexist_according_to_person prior later personExists humanExists person notYet humanity
  have no := fun g => modes.1.2 (requiresHumanity _ g)
  exact ⟨⟨modes.1.1,promise.1,no⟩,⟨modes.2.1.1,promise.2⟩,fun law => no (law _ promise.1)⟩

/-- ST I. 46.1, co. What the argument from freedom proves. -/
theorem freedom_about_the_duration_of_a_created_effect_blocks_necessity_of_its_beginningless_duration
    (Kind : Type)
    (willedAlways worldAlways : Kind → Prop)
    (causal : ∀ h, worldAlways h → willedAlways h)
    (choice : ∃ h, ¬ willedAlways h)
    : (∃ h, ¬ willedAlways h ∧ ¬ worldAlways h) ∧ ¬ (∀ h, worldAlways h) := by
  obtain ⟨h,openChoice⟩ := choice
  have necessity := beginningless_duration_does_not_follow_necessarily Kind willedAlways worldAlways causal ⟨h,openChoice⟩
  exact ⟨⟨h,openChoice,fun e => openChoice (causal _ e)⟩,necessity⟩

/-- ST I. 46.1, co. Which thesis a physical argument refutes. -/
theorem refuting_a_world_that_begins_from_an_already_existing_rest_does_not_refute_a_world_whose_movable_subjects_begin
    (Kind : Type)
    (eternalRest firstCreation : Kind)
    (positsPriorRest excluded begins : Kind → Prop)
    (models : (begins eternalRest ∧ positsPriorRest eternalRest) ∧ (begins firstCreation ∧ ¬ positsPriorRest firstCreation))
    (exactReach : ∀ x, excluded x ↔ positsPriorRest x)
    : (excluded eternalRest ∧ ¬ excluded firstCreation) ∧ ¬ (∀ x, begins x → excluded x) := by
  have no := fun e => models.2.2 ((exactReach _).1 e)
  exact ⟨⟨(exactReach _).2 models.1.2,no⟩,fun rule => no (rule _ models.2.1)⟩

/-- ST I. 46.1, co. A comparison with Maimonides. -/
theorem holding_that_ancient_motion_is_the_best_supported_option_does_not_amount_to_a_necessary_demonstration
    (Kind : Type)
    (ancient initial : Kind)
    (support : Kind → Nat)
    (admissible excludedAlternative necessary : Kind → Prop)
    (preference : support initial < support ancient)
    (otherCase : admissible initial ∧ ¬ excludedAlternative initial)
    (requirement : necessary ancient → excludedAlternative initial)
    : (support initial < support ancient ∧ ¬ necessary ancient) ∧ ancient ≠ initial := ⟨⟨preference,fun proof => otherCase.2 (requirement proof)⟩,fun eq => (Nat.ne_of_lt preference) (congrArg support eq.symm)⟩

/-- ST I. 46.1, ad 1 Three senses of possible. -/
theorem active_power_and_consistency_can_supply_possibility_even_without_a_material_passive_capacity
    (Kind : Type)
    (world : Kind)
    (producible consistent passiveMaterial possible : Kind → Prop)
    (divinePower : producible world)
    (terms : consistent world)
    (noMatter : ¬ passiveMaterial world)
    (ways : ∀ x, possible x ↔ producible x ∨ consistent x ∨ passiveMaterial x)
    : ((producible world ∧ consistent world) ∧ possible world) ∧ ¬ (∀ x, possible x → passiveMaterial x) := by
  have pos := (ways _).2 (Or.inl divinePower)
  exact ⟨⟨⟨divinePower,terms⟩,pos⟩,fun rule => noMatter (rule _ pos)⟩

/-- ST I. 46.1, ad 2 From the time it has the power. -/
theorem an_indestructible_thing_can_exist_from_a_first_stage_and_persist_at_every_later_stage
    (Kind : Type)
    (bearer : Kind)
    (existsAt : Kind → Nat → Prop)
    (origin : ∀ n, existsAt bearer n ↔ 1 ≤ n)
    : (¬ existsAt bearer 0 ∧ existsAt bearer 1) ∧ (∀ n, existsAt bearer n → existsAt bearer (n+1)) := by
  refine ⟨⟨fun h => (by decide : ¬ ((1:Nat) ≤ 0)) ((origin _).1 h),(origin _).2 (Nat.le_refl _)⟩,?_⟩
  exact fun n h => (origin _).2 (Nat.le_trans ((origin _).1 h) (Nat.le_succ _))

/-- ST I. 46.1, ad 3 The two arguments from Aristotle. -/
theorem absence_of_a_subject_for_matter_and_of_a_contrary_for_heaven_excludes_two_modes_of_generation
    (Kind : Type)
    (matter heaven : Kind)
    (generated created hasSubstrate hasContrary : Kind → Prop)
    (physical : ¬ hasSubstrate matter ∧ ¬ hasContrary heaven)
    (matterMode : generated matter → hasSubstrate matter)
    (skyMode : generated heaven → hasContrary heaven)
    (creation : created matter ∧ created heaven)
    : (created matter ∧ ¬ generated matter) ∧ (created heaven ∧ ¬ generated heaven) ∧ ¬ (∀ x, created x → generated x) := by
  have noMatter := fun g => physical.1 (matterMode g)
  have noSky := fun g => physical.2 (skyMode g)
  exact ⟨⟨creation.1,noMatter⟩,⟨creation.2,noSky⟩,fun rule => noSky (rule _ creation.2)⟩

/-- ST I. 46.1, ad 4 A void requires a place. -/
theorem absence_of_an_occupied_place_cannot_establish_a_void_when_there_is_no_spatial_receptacle
    (Kind : Type)
    (room beforeWorld : Kind)
    (place occupied void : Kind → Prop)
    (roomData : place room ∧ ¬ occupied room)
    (initial : ¬ place beforeWorld ∧ ¬ occupied beforeWorld)
    (criterion : ∀ s, void s ↔ place s ∧ ¬ occupied s)
    : (void room ∧ ¬ void beforeWorld) ∧ ¬ (∀ s, ¬ occupied s → void s) := by
  have no := fun h => initial.1 ((criterion _).1 h).1
  exact ⟨⟨(criterion _).2 roomData,no⟩,fun law => no (law _ initial.2)⟩

/-- ST I. 46.1, ad 5 Beginning to be and beginning to move. -/
theorem a_first_moving_subject_can_move_throughout_its_duration_without_transitioning_from_an_earlier_rest
    (Person : Type)
    (firstBody : Person)
    (existsAt movesAt : Person → Nat → Prop)
    (initial : existsAt firstBody 0)
    (movingWhenPresent : ∀ n, existsAt firstBody n → movesAt firstBody n)
    : movesAt firstBody 0 ∧ ¬ (∃ n, existsAt firstBody n ∧ ¬ movesAt firstBody n) := ⟨movingWhenPresent _ initial,fun ⟨n,h,rest⟩ => rest (movingWhenPresent n h)⟩

/-- ST I. 46.1, ad 6 A builder’s tomorrow and the creation of time. -/
theorem a_work_that_supplies_its_temporal_measure_does_not_wait_for_an_independently_available_time
    (Kind : Type)
    (builder creation : Kind)
    (presupposesTime waits : Kind → Prop)
    (builderData : waits builder)
    (delay : ∀ x, waits x → presupposesTime x)
    (measures : ¬ presupposesTime creation)
    : (presupposesTime builder ∧ ¬ waits creation) ∧ builder ≠ creation := by
  have available := delay _ builderData
  exact ⟨⟨available,fun w => measures (delay _ w)⟩,fun eq => measures (eq ▸ available)⟩

/-- ST I. 46.1, ad 7 The boundary and the interior. -/
theorem a_time_with_a_first_instant_still_has_both_an_earlier_and_a_later_instant_at_every_positive_stage
    (first : Nat)
    (origin : first = 0)
    : (¬ (∃ n, n < first)) ∧ (∀ n : Nat, (∃ e, e < n+1) ∧ (∃ l, n+1 < l)) := by
  refine ⟨fun ⟨n,h⟩ => Nat.not_lt_zero n (origin ▸ h),?_⟩
  exact fun n => ⟨⟨n,Nat.lt_succ_self _⟩,⟨n+2,Nat.lt_succ_self _⟩⟩

/-- ST I. 46.1, ad 8 Two readings of before. -/
theorem a_real_priority_of_eternity_can_be_affirmed_without_any_earlier_member_of_cosmic_time
    (Kind : Type)
    (comparison : Kind)
    (priorityOfEternity imaginesEarlier realEarlier : Kind → Prop)
    (eternity : priorityOfEternity comparison)
    (imagination : imaginesEarlier comparison)
    (boundary : ¬ realEarlier comparison)
    : (priorityOfEternity comparison ∧ imaginesEarlier comparison) ∧ ¬ (∀ x, imaginesEarlier x → realEarlier x) := ⟨⟨eternity,imagination⟩,fun law => boundary (law _ imagination)⟩

/-- ST I. 46.1, ad 9 What a sufficient voluntary cause guarantees. -/
theorem a_sufficient_will_can_realize_the_beginning_it_specifies_without_realizing_a_beginningless_world
    (Kind : Type)
    (decree : Kind)
    (sufficient willsBeginning realizesBeginning beginningless : Kind → Prop)
    (cause : sufficient decree ∧ willsBeginning decree)
    (fulfillment : ∀ w, sufficient w → willsBeginning w → realizesBeginning w)
    (opposed : ∀ w, realizesBeginning w → ¬ beginningless w)
    : (realizesBeginning decree ∧ ¬ beginningless decree) ∧ ¬ (∀ w, sufficient w → beginningless w) := by
  have event := fulfillment _ cause.1 cause.2
  have no := opposed _ event
  exact ⟨⟨event,no⟩,fun rule => no (rule _ cause.1)⟩

/-- ST I. 46.1, ad 10 Action and the temporal content of a plan. -/
theorem the_permanence_of_a_plan_is_compatible_with_the_temporal_boundary_in_its_content
    (Kind : Type)
    (earlier beginning : Kind)
    (planned present specified : Kind → Prop)
    (limit : ¬ specified earlier ∧ specified beginning)
    (constantPlan : ∀ t, planned t)
    (execution : ∀ t, present t ↔ specified t)
    : (planned earlier ∧ present beginning) ∧ ¬ (∀ t, planned t → present t) := by
  have bounded := an_enduring_plan_with_a_specified_beginning_need_not_have_an_always_present_work Kind earlier beginning planned present specified limit constantPlan execution
  exact ⟨⟨bounded.1.1,bounded.2.2⟩,fun transfer => bounded.2.1 (transfer _ bounded.1.1)⟩

end Aquinas.Prima
