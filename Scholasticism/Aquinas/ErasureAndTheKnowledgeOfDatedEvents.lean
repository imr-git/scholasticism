import Scholasticism.Aquinas.NatureGraceAndTheEndOfEnrollment

namespace Aquinas.Prima

/-- ST I. 24.3, arg. 1 Augustine on the final book. -/
theorem unchanging_foreknowledge_protects_a_strict_entry_when_its_content_is_a_fixed_election
    (Kind : Type)
    (early late : Kind)
    (registered elected : Kind → Prop)
    (recorded : registered early)
    (knowledge : ∀ t, registered t ↔ elected t)
    (fixedElection : ∀ s t, elected s → elected t)
    : registered late ∧ ¬ (elected early ∧ ¬ registered late) := by
  have h := (knowledge late).mpr (fixedElection early late ((knowledge early).mp recorded))
  exact ⟨h,fun v => v.2 h⟩

/-- ST I. 24.3, arg. 2 What follows from the permanence of the book?. -/
theorem the_invariance_of_a_subject_would_make_every_recorded_condition_invariant_only_under_a_mode_transfer
    (Person Kind : Type)
    (early late : Kind)
    (book : Person)
    (fixed : Person → Prop)
    (written : Person → Kind → Prop)
    (abides : fixed book)
    (first : written book early)
    (modeTransfer : ∀ b s t, fixed b → written b s → written b t)
    : written book late ∧ ¬ (written book early ∧ ¬ written book late) := by
  have h := modeTransfer book early late abides first
  exact ⟨h,fun v => v.2 h⟩

/-- ST I. 24.3, arg. 3 Does the opposite operation occur?. -/
theorem erasure_is_impossible_if_every_loss_would_require_some_new_enrollment_and_no_new_enrollment_is_possible
    (Kind : Type)
    (erased newlyWritten : Kind → Prop)
    (opposition : ∀ x, erased x → (∃ y, newlyWritten y))
    (fixed : ∀ y, ¬ newlyWritten y)
    : ¬ (∃ x, erased x) := by
  rintro ⟨x,e⟩
  obtain ⟨y,n⟩ := opposition _ e
  exact fixed _ n

/-- ST I. 24.3, s. c. The two clauses of the Psalm. -/
theorem the_psalms_parallel_clauses_link_erasure_with_absence_from_the_righteous_without_entailing_prior_final_election
    (Kind : Type)
    (person : Kind)
    (thoughtEnrolled nowAbsent earlierStrict laterStrict : Kind → Prop)
    (belief : thoughtEnrolled person)
    (petitionFulfilled : nowAbsent person)
    (gloss : ∀ x, nowAbsent x → ¬ laterStrict x)
    (forever : ∀ x, earlierStrict x → laterStrict x)
    : thoughtEnrolled person ∧ ¬ earlierStrict person ∧ ¬ laterStrict person := by
  have n := gloss _ petitionFulfilled
  exact ⟨belief,fun r => n (forever _ r),n⟩

/-- ST I. 24.3, co. The gloss’s account of apparent erasure. -/
theorem an_observer_can_discover_a_mistake_about_election_without_any_change_in_the_persons_strict_entry
    (Kind : Type)
    (early late : Kind)
    (believed strict : Kind → Prop)
    (initial : believed early)
    (discovery : ¬ believed late)
    (error : ¬ strict early)
    (fixed : ∀ s t, strict s ↔ strict t)
    : early ≠ late ∧ ¬ strict late ∧ ¬ (∀ t, believed t → strict t) := ⟨fun same => discovery (same ▸ initial),fun h => error ((fixed early late).mpr h),fun r => error (r _ initial)⟩

/-- ST I. 24.3, co. A promise that concerns the person. -/
theorem the_promise_to_the_victor_and_real_grace_allow_a_real_qualified_erasure_without_erasing_the_strict_election
    (Person Kind : Type)
    (person : Person)
    (early late : Kind)
    (grace conditional : Person → Kind → Prop)
    (elect strict : Person → Prop)
    (gift : grace person early)
    (fall : ¬ grace person late)
    (present : ∀ p t, conditional p t ↔ grace p t)
    (eternal : ∀ p, strict p ↔ elect p)
    : conditional person early ∧ ¬ conditional person late ∧ (strict person ↔ elect person) ∧ early ≠ late := by
  have h := qualified_erasure_with_an_unchanging_register Person Kind person early late grace conditional elect strict gift fall present eternal
  exact ⟨h.1,h.2.1,h.2.2,fun same => fall (same ▸ gift)⟩

/-- ST I. 24.3, co. The Master’s real present qualification. -/
theorem present_righteousness_can_ground_a_true_entry_at_one_time_without_guaranteeing_perseverance
    (Kind : Type)
    (disciple : Kind)
    (justNow charity perseveres finallyGood presentEntry : Kind → Prop)
    (justice : justNow disciple)
    (actual : ∀ p, justNow p → charity p)
    (loss : ¬ finallyGood disciple)
    (permanence : ∀ p, perseveres p → finallyGood p)
    (entry : ∀ p, charity p → presentEntry p)
    : (presentEntry disciple ∧ ¬ perseveres disciple) ∧ ¬ (∀ p, presentEntry p → perseveres p) := by
  have h := Lombard.being_good_for_a_time_does_not_entail_final_perseverance disciple justNow charity perseveres finallyGood justice actual loss permanence
  have e := entry _ h.1
  have n : ¬ perseveres disciple := fun k => loss (permanence _ k)
  exact ⟨⟨e,n⟩,fun all => n (all _ e)⟩

/-- ST I. 24.3, ad 1 The dated object of foreknowledge. -/
theorem knowing_a_dated_change_in_grace_without_error_leaves_no_stage_at_which_its_former_date_is_forgotten
    (Person Kind : Type)
    (early late : Kind)
    (hasGrace : Kind → Prop)
    (represented : Person → Kind → Prop)
    (given : hasGrace early)
    (fall : ¬ hasGrace late)
    (accurate : ∀ s t, represented s t ↔ hasGrace t)
    : (∀ s, represented s early ∧ ¬ represented s late) ∧ ¬ (∃ s, ¬ represented s early) := by
  have h := Lombard.a_changing_series_of_created_events_can_be_known_without_a_change_in_the_knowledge_of_any_dated_event early late hasGrace represented given fall accurate
  exact ⟨h.1,fun ⟨s,n⟩ => n (h.1 s).1⟩

/-- ST I. 24.3, ad 2 Being known and existing in one’s own nature. -/
theorem the_same_immanent_representation_is_compatible_with_a_change_in_the_conditional_relation_it_represents
    (Person Kind : Type)
    (before after : Person)
    (hasGrace : Person → Prop)
    (representation : Person → Kind)
    (change : hasGrace before ∧ ¬ hasGrace after)
    (fixed : representation before = representation after)
    : representation before = representation after ∧ ¬ (∀ s t, representation s = representation t → (hasGrace s ↔ hasGrace t)) := by
  have h := change_of_an_exterior_correlative_does_not_force_change_in_an_immanent_act_or_representation Person Kind after before hasGrace representation ⟨change.2,change.1⟩ fixed.symm
  exact ⟨fixed,h.2⟩

/-- ST I. 24.3, ad 3 New inscription under the same qualified sense. -/
theorem qualified_enrollment_can_begin_anew_after_loss_and_both_dated_transitions_can_be_foreknown
    (Kind : Type)
    (first middle last : Kind)
    (grace entry knownAsSigned : Kind → Prop)
    (start : grace first)
    (lapse : ¬ grace middle)
    (restored : grace last)
    (figure : ∀ t, entry t ↔ grace t)
    (knowledge : ∀ t, knownAsSigned t ↔ entry t)
    : (entry first ∧ ¬ entry middle ∧ entry last) ∧ (knownAsSigned first ∧ ¬ knownAsSigned middle ∧ knownAsSigned last) := by
  have f := (figure _).mpr start
  have m : ¬ entry middle := fun h => lapse ((figure _).mp h)
  have l := (figure _).mpr restored
  exact ⟨⟨f,m,l⟩,⟨(knowledge _).mpr f,fun h => m ((knowledge _).mp h),(knowledge _).mpr l⟩⟩

end Aquinas.Prima
