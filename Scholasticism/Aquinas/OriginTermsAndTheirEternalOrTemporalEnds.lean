import Scholasticism.Aquinas.OriginAndANewModeOfPresence

namespace Aquinas.Prima

/-- ST I. 43.2, arg. 1 Does the eternal birth date the mission. -/
theorem identifying_the_time_of_sending_with_the_time_of_paternal_generation_would_make_mission_eternal
    (Kind : Type)
    (born sent : Kind → Prop)
    (generation : ∀ t, born t)
    (synchronization : ∀ t, born t → sent t)
    : (∀ t, sent t) ∧ ¬ (∃ t, ¬ sent t) := by
  have h := fun t => synchronization t (generation t)
  exact ⟨h,fun ⟨t,no⟩ => no (h t)⟩

/-- ST I. 43.2, arg. 2 New predication and intrinsic change. -/
theorem the_rule_requiring_intrinsic_change_for_every_new_predicate_would_exclude_temporal_sending
    (Kind : Type)
    (state : Kind → Kind)
    (sent : Kind → Prop)
    (newness : ∀ s t, ¬ sent s → sent t → state s ≠ state t)
    (immutable : ∀ s t, state s = state t)
    : ¬ (∃ s t, ¬ sent s ∧ sent t) := by
  rintro ⟨s,t,b,a⟩
  exact newness _ _ b a (immutable _ _)

/-- ST I. 43.2, arg. 3 The scope of procession. -/
theorem an_eternal_procession_yields_an_eternal_mission_only_if_what_mission_adds_is_already_included
    (Kind : Type)
    (before : Kind)
    (proceeds mission recipient : Kind → Prop)
    (origin : ∀ t, proceeds t)
    (absence : ¬ recipient before)
    (needed : ∀ t, mission t → recipient t)
    (includes : ∀ t, mission t → proceeds t)
    : (∀ t, mission t → proceeds t) ∧ ¬ (∀ t, proceeds t → mission t) := ⟨includes,fun converse => absence (needed _ (converse _ (origin _)))⟩

/-- ST I. 43.2, s. c. The fullness of time. -/
theorem pauls_sending_at_the_fullness_of_time_has_a_temporal_terminus_in_the_birth_from_a_woman
    (Kind : Type)
    (before fullness : Kind)
    (sonExists birthFromWoman sent : Kind → Prop)
    (paul : birthFromWoman fullness ∧ sent fullness)
    (earlier : sonExists before ∧ ¬ birthFromWoman before)
    (manifestation : ∀ t, sent t → birthFromWoman t)
    : (sonExists before ∧ ¬ sent before) ∧ sent fullness ∧ before ≠ fullness := by
  have no := fun h => earlier.2 (manifestation _ h)
  exact ⟨⟨earlier.1,no⟩,paul.2,fun e => earlier.2 (e.symm ▸ paul.1)⟩

/-- ST I. 43.2, co. Which expressions fix an end. -/
theorem specifying_the_terminus_separates_generation_and_spiration_from_mission_and_giving
    (Kind : Type)
    (divineBirth visible invisible : Kind)
    (process hasEternalEnd hasTemporalEnd mission : Kind → Prop)
    (cases : process divineBirth ∧ process visible ∧ process invisible)
    (ends : hasEternalEnd divineBirth ∧ hasTemporalEnd visible ∧ hasTemporalEnd invisible)
    (distinct : ∀ t, hasEternalEnd t → ¬ hasTemporalEnd t)
    (rule : ∀ t, mission t ↔ process t ∧ hasTemporalEnd t)
    : (¬ mission divineBirth ∧ mission visible ∧ mission invisible) ∧ ¬ (∀ t, process t → hasEternalEnd t) := by
  have no := distinct _ ends.1
  refine ⟨⟨fun m => no ((rule _).1 m).2,(rule _).2 ⟨cases.2.1,ends.2.1⟩,(rule _).2 ⟨cases.2.2,ends.2.2⟩⟩,?_⟩
  intro all
  exact distinct _ (all _ cases.2.1) ends.2.1

/-- ST I. 43.2, co. A gift and its giving. -/
theorem the_eternal_personal_gift_can_precede_every_giving_to_an_actual_recipient
    (Kind Person : Type)
    (early : Kind)
    (proceeds gift : Kind → Prop)
    (given existsAt : Kind → Person → Prop)
    (origin : ∀ t, proceeds t)
    (title : ∀ t, proceeds t → gift t)
    (beforeRecipient : ∀ p, ¬ existsAt early p)
    (reception : ∀ t p, given t p → existsAt t p)
    : (∀ t, gift t) ∧ ¬ (∀ t, gift t → (∃ p, given t p)) := by
  have h := Lombard.eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature early proceeds gift given existsAt origin title beforeRecipient reception
  obtain ⟨t,n,no⟩ := h.2
  exact ⟨h.1,fun general => (general t n).elim (fun p v => no p v)⟩

/-- ST I. 43.2, ad 1 The two readings offered in the Summa. -/
theorem the_temporal_birth_and_the_eternal_ground_of_being_sendable_answer_different_questions
    (Kind : Type)
    (before fullness : Kind)
    (fromFather sendable bornFromMary visiblySent : Kind → Prop)
    (paternal : ∀ t, fromFather t)
    (apt : ∀ t, fromFather t → sendable t)
    (visible : ∀ t, visiblySent t ↔ bornFromMary t)
    (difference : ¬ bornFromMary before ∧ bornFromMary fullness)
    : (sendable before ∧ ¬ visiblySent before) ∧ (sendable fullness ∧ visiblySent fullness) ∧ ¬ (∀ t, sendable t → visiblySent t) := by
  have a := apt _ (paternal before)
  have no := fun h => difference.1 ((visible _).1 h)
  exact ⟨⟨a,no⟩,⟨apt _ (paternal fullness),(visible _).2 difference.2⟩,fun coincide => no (coincide _ a)⟩

/-- ST I. 43.2, ad 1 Gregory’s own test of the second interpretation. -/
theorem gregorys_unincarnate_spirit_excludes_restricting_all_mission_to_incarnation
    (Person : Type)
    (son spirit : Person)
    (comesFrom sent incarnate : Person → Prop)
    (origins : comesFrom son ∧ comesFrom spirit)
    (missions : sent son ∧ sent spirit)
    (visible : incarnate son)
    (unincarnate : ¬ incarnate spirit)
    : (∃ p, comesFrom p ∧ sent p ∧ incarnate p) ∧ (∃ p, comesFrom p ∧ sent p ∧ ¬ incarnate p) ∧ ¬ (∀ p, sent p → incarnate p) := ⟨⟨son,origins.1,missions.1,visible⟩,⟨spirit,origins.2,missions.2,unincarnate⟩,fun onlyOne => unincarnate (onlyOne _ missions.2)⟩

/-- ST I. 43.2, ad 2 The beginning occurs in the creature. -/
theorem a_new_reception_can_change_whom_the_mission_is_said_to_reach_while_the_divine_state_is_fixed
    (Kind : Type)
    (early late : Kind)
    (possesses saidToReceiveMission : Kind → Prop)
    (divineState : Kind → Kind)
    (before : ¬ possesses early)
    (after : possesses late)
    (correlation : ∀ t, saidToReceiveMission t ↔ possesses t)
    (unchanged : divineState early = divineState late)
    : (¬ saidToReceiveMission early ∧ saidToReceiveMission late ∧ divineState early = divineState late) ∧ early ≠ late := the_animal_changes_the_columns_right_hand_designation_without_a_change_in_the_column Kind early late possesses saidToReceiveMission divineState before after correlation unchanged

/-- ST I. 43.2, ad 3 Why procession is called twofold. -/
theorem diverse_termini_of_procession_do_not_double_the_personal_source
    (Kind Person : Type)
    (eternal temporal : Kind)
    (oneSource : Person)
    (startsFrom : Kind → Person)
    (endOf : Kind → Kind)
    (shared : startsFrom eternal = oneSource ∧ startsFrom temporal = oneSource)
    (difference : endOf eternal ≠ endOf temporal)
    : (startsFrom eternal = startsFrom temporal ∧ eternal ≠ temporal) ∧ ¬ (∀ x y, endOf x ≠ endOf y → startsFrom x ≠ startsFrom y) := by
  have same := shared.1.trans shared.2.symm
  exact ⟨⟨same,fun e => difference (congrArg endOf e)⟩,fun law => law _ _ difference same⟩

end Aquinas.Prima
