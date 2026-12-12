import Scholasticism.Aquinas.TheObjectOfFearAndSorrowWithoutABodilyPassion

namespace Aquinas.Prima

/-- ST I. 64.4, arg. 1 Can a place affect a spirit?. -/
theorem absence_of_a_bodily_alteration_from_place_rules_out_a_penal_place_only_under_a_physical_definition_of_its_effect
    (Person Kind : Type)
    (demon : Person)
    (alters penal : Kind → Person → Prop)
    (spiritual : Person → Prop)
    (spirit : spiritual demon)
    (immaterial : ∀ d, spiritual d → (∀ l, ¬ alters l d))
    (physicalReading : ∀ l d, penal l d → alters l d)
    : ∀ l, ¬ penal l demon := by
  intro l h
  exact immaterial _ spirit l (physicalReading _ _ h)

/-- ST I. 64.4, arg. 2 The limit of an argument from gravity. -/
theorem a_common_due_place_for_the_graver_fault_excludes_an_additional_assignment_only_if_the_due_place_is_exclusive
    (Person Kind : Type)
    (human demon : Person)
    (hell air : Kind)
    (gravity : Person → Nat)
    (due assigned : Person → Kind → Prop)
    (lesser : due human hell)
    (degree : gravity human ≤ gravity demon)
    (retribution : ∀ p q, due p hell → gravity p ≤ gravity q → due q hell)
    (uniquePlace : ∀ p l, due p hell → assigned p l → l = hell)
    (apart : air ≠ hell)
    : due demon hell ∧ ¬ assigned demon air := by
  have h := retribution _ _ lesser degree
  exact ⟨h,fun a => apart (uniquePlace _ _ h a)⟩

/-- ST I. 64.4, arg. 3 Fire and local presence. -/
theorem the_absence_of_fire_from_the_air_excludes_a_penal_assignment_only_if_the_punitive_fire_must_be_present_wherever_the_spirit_is_assigned
    (Kind : Type)
    (air : Kind)
    (localFire assigned : Kind → Prop)
    (punishedByFire : Prop)
    (sentence : punishedByFire)
    (clearAir : ¬ localFire air)
    (localization : ∀ l, assigned l → punishedByFire → localFire l)
    : ¬ assigned air ∧ punishedByFire := by
  exact ⟨fun a => clearAir (localization _ a sentence),sentence⟩

/-- ST I. 64.4, s. c. Augustine’s hypothesis about the dark air. -/
theorem a_prison_assigned_until_judgment_imposes_an_interim_limit_without_entailing_the_proposed_change_from_celestial_to_aerial_bodies
    (Kind : Type)
    (celestial aerial : Kind)
    (restrictsToAir changesBody : Kind → Prop)
    (first : restrictsToAir celestial ∧ changesBody celestial)
    (second : restrictsToAir aerial ∧ ¬ changesBody aerial)
    : (∃ r, restrictsToAir r ∧ changesBody r) ∧ ¬ (∀ r, restrictsToAir r → changesBody r) ∧ celestial ≠ aerial := by
  exact ⟨⟨celestial,first⟩,fun all => second.2 (all _ second.1),fun e => second.2 (e ▸ first.2)⟩

/-- ST I. 64.4, co. Two reasons for assignment. -/
theorem a_penal_condition_and_a_providential_trial_can_assign_different_places_under_different_considerations
    (Person Kind : Type)
    (spirit : Person)
    (now hell air : Kind)
    (punished tests byGuilt byTrial : Person → Kind → Prop)
    (locationForGuilt locationForTrial : Person → Kind)
    (condition : punished spirit now)
    (task : tests spirit now)
    (guilt : ∀ p t, punished p t → byGuilt p t)
    (governance : ∀ p t, tests p t → byTrial p t)
    (placeOne : byGuilt spirit now → locationForGuilt spirit = hell)
    (placeTwo : byTrial spirit now → locationForTrial spirit = air)
    (apart : hell ≠ air)
    : (byGuilt spirit now ∧ byTrial spirit now) ∧ locationForGuilt spirit ≠ locationForTrial spirit := by
  have h := punishment_and_an_interim_providential_task Person Kind spirit now punished tests byGuilt byTrial condition task guilt governance
  exact ⟨h,fun e => apart ((placeOne h.1).symm.trans (e.trans (placeTwo h.2)))⟩

/-- ST I. 64.4, co. Who is already in hell?. -/
theorem an_occupied_prison_before_judgment_leaves_open_whether_the_same_fallen_spirit_is_always_there
    (Person Kind : Type)
    (held : Person → Kind → Prop)
    (now : Kind)
    (staffed : ∀ t, ∃ p, held p t)
    (rotation : ∀ p, ∃ t, ¬ held p t)
    : (∃ p, held p now) ∧ ¬ (∃ p, ∀ t, held p t) := by
  have h := Lombard.occupation_of_a_prison_at_every_time_need_not_fix_which_spirit_is_there held staffed rotation
  exact ⟨h.1 now,h.2⟩

/-- ST I. 64.4, co. The terminus of the trial. -/
theorem the_end_of_a_task_for_human_wayfarers_can_end_the_assignment_to_the_air_while_the_judgment_due_for_guilt_persists
    (Kind : Type)
    (now last : Kind)
    (wayfarers trial penalDue : Kind → Prop)
    (present : trial now)
    (relation : ∀ t, trial t → wayfarers t)
    (judgmentDay : ¬ wayfarers last)
    (sentence : penalDue now ∧ penalDue last)
    : (trial now ∧ ¬ trial last) ∧ penalDue last ∧ now ≠ last := by
  have h := fun t => judgmentDay (relation _ t)
  exact ⟨⟨present,h⟩,sentence.2,fun e => h (e ▸ present)⟩

/-- ST I. 64.4, ad 1 A penal place and a spiritual occupant. -/
theorem a_place_apprehended_as_contrary_to_the_will_can_cause_sorrow_without_altering_the_substance_of_its_occupant
    (Person Kind : Type)
    (spirit : Person)
    (place : Kind)
    (apprehends unwelcome : Person → Kind → Prop)
    (grieves changes : Person → Prop)
    (penal : Kind → Person → Prop)
    (assignment : apprehends spirit place ∧ unwelcome spirit place)
    (reluctance : ∀ s l, apprehends s l → unwelcome s l → grieves s)
    (character : ∀ s l, apprehends s l → unwelcome s l → grieves s → penal l s)
    (nature : ¬ changes spirit)
    : (grieves spirit ∧ penal place spirit) ∧ ¬ (∀ l s, penal l s → changes s) := by
  have h := reluctance _ _ assignment.1 assignment.2
  have p := character _ _ assignment.1 assignment.2 h
  exact ⟨⟨h,p⟩,fun all => nature (all _ _ p)⟩

/-- ST I. 64.4, ad 2 What is unequal in the comparison?. -/
theorem the_souls_same_natural_rank_does_not_supply_the_intermediate_order_on_which_the_argument_for_an_additional_assignment_depends
    (Person : Type)
    (soul human spirit : Person)
    (rank : Person → Nat)
    (roleBySuperiority : Person → Person → Prop)
    (souls : rank soul = rank human)
    (angel : rank human < rank spirit)
    (reason : ∀ p q, roleBySuperiority p q → rank q < rank p)
    : (rank human < rank spirit ∧ ¬ roleBySuperiority soul human) ∧ soul ≠ spirit := by
  refine ⟨⟨angel,?_⟩,?_⟩
  · intro r
    have h := reason _ _ r
    omega
  · intro e
    have same := congrArg rank e
    omega

/-- ST I. 64.4, ad 3 A house in heaven. -/
theorem a_present_heavenly_dwelling_excludes_the_universal_postponement_of_reward_while_leaving_a_demonstration_specific_to_fallen_angels_still_to_be_supplied
    (Person : Type)
    (just evilSoul demon : Person)
    (recompensed : Person → Prop)
    (parallel : Person → Person → Prop)
    (paul : recompensed just)
    (wicked : recompensed evilSoul)
    (parity : parallel evilSoul demon)
    (sharing : ∀ p q, parallel p q → recompensed p → recompensed q)
    : ¬ (∀ p, ¬ recompensed p) ∧ recompensed demon := by
  exact ⟨fun all => all _ paul,sharing _ _ parity wicked⟩

/-- ST I. 64.4, ad 3 The bishop away from his chair. -/
theorem a_bishops_honor_can_remain_while_he_is_away_from_his_chair_and_a_sentence_can_remain_present_to_a_spirit_away_from_its_place
    (Person Kind : Type)
    (bishop spirit : Person)
    (chair fire : Kind)
    (present entitled conscious affected : Person → Kind → Prop)
    (absence : ¬ present bishop chair ∧ ¬ present spirit fire)
    (status : entitled bishop chair ∧ entitled spirit fire)
    (knowledge : conscious bishop chair ∧ conscious spirit fire)
    (continuity : ∀ p l, entitled p l → conscious p l → affected p l)
    : (affected bishop chair ∧ affected spirit fire) ∧ ¬ (∀ p l, affected p l → present p l) := by
  have h := continuity _ _ status.1 knowledge.1
  have s := continuity _ _ status.2 knowledge.2
  exact ⟨⟨h,s⟩,fun all => absence.2 (all _ _ s)⟩

/-- ST I. 64.4, ad 3 Bede, the ordinary gloss, and a rival explanation. -/
theorem continuing_torment_in_two_places_does_not_settle_whether_material_fire_is_attached_to_the_traveler
    (Kind : Type)
    (air hell : Kind)
    (tormented boundHere : Kind → Prop)
    (continuity : tormented air ∧ tormented hell)
    (placement : ¬ boundHere air ∧ boundHere hell)
    : (tormented air ∧ ¬ boundHere air) ∧ (tormented hell ∧ boundHere hell) ∧ ¬ (∀ l, tormented l → boundHere l) := by
  exact ⟨⟨continuity.1,placement.1⟩,⟨continuity.2,placement.2⟩,fun all => placement.1 (all _ continuity.1)⟩

/-- ST I. 64.4, ad 3 Luke’s abyss and Mark’s region. -/
theorem a_request_to_remain_in_the_region_for_the_sake_of_doing_harm_does_not_imply_relief_from_the_penalty_already_carried_there
    (Kind : Type)
    (region abyss : Kind)
    (penalty opportunity : Kind → Nat)
    (prefers : Kind → Kind → Prop)
    (sameSentence : penalty region = penalty abyss)
    (motive : opportunity abyss < opportunity region)
    (desire : ∀ l k, opportunity k < opportunity l → prefers l k)
    : prefers region abyss ∧ ¬ (penalty region < penalty abyss) ∧ region ≠ abyss := by
  have p := desire _ _ motive
  refine ⟨p,?_,?_⟩
  · omega
  · intro e
    have same := congrArg opportunity e
    omega

end Aquinas.Prima
