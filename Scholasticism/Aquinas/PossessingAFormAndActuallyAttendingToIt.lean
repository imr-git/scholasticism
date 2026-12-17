import Scholasticism.Aquinas.DisclosedMysteriesAndTheLimitsOfTheAngelicCommission

namespace Aquinas.Prima

/-- ST I. 58.1, arg. 1 Movement in physics and in the divine names. -/
theorem taking_every_dionysian_movement_of_an_intellect_as_an_unfinished_physical_change_would_make_its_operation_potential
    (Kind : Type)
    (understanding : Kind)
    (dionysian incomplete towardTerm : Kind → Prop)
    (motion : dionysian understanding)
    (transfer : ∀ x, dionysian x → incomplete x)
    (physics : ∀ x, incomplete x → towardTerm x)
    : incomplete understanding ∧ towardTerm understanding := by
  have h := transfer _ motion
  exact ⟨h,physics _ h⟩

/-- ST I. 58.1, arg. 2 What the angels desire to behold. -/
theorem desire_for_an_object_yields_a_capacity_for_later_acquisition_only_under_the_premise_of_its_present_absence
    (Kind : Type)
    (object : Kind)
    (desired held attainable : Kind → Prop)
    (verse : desired object)
    (privation : ∀ x, desired x → ¬ held x)
    (possibility : ∀ x, desired x → attainable x)
    : (∃ x, attainable x ∧ ¬ held x) ∧ ¬ (∀ x, desired x → held x) := by
  have n := privation _ verse
  exact ⟨⟨_,possibility _ verse,n⟩,fun all => n (all _ verse)⟩

/-- ST I. 58.1, arg. 3 From the substance’s mode to its cognition. -/
theorem potency_in_a_created_substance_implies_an_interval_of_unrealized_knowledge_only_with_a_temporal_transfer_rule
    (Person Kind : Type)
    (angel : Person)
    (hasCapacity : Person → Prop)
    (actualAt : Person → Kind → Prop)
    (metaphysical : hasCapacity angel)
    (complete : ∀ t, actualAt angel t)
    : hasCapacity angel ∧ ¬ (∀ x, hasCapacity x → (∃ t, ¬ actualAt x t)) := by
  refine ⟨metaphysical,?_⟩
  intro moves
  obtain ⟨t,n⟩ := moves _ metaphysical
  exact n (complete t)

/-- ST I. 58.1, s. c. Augustine’s comparison with human reasoning. -/
theorem continuous_actual_contemplation_of_the_word_excludes_an_interruption_with_respect_to_that_object
    (Kind : Type)
    (sinceCreation contemplates : Kind → Prop)
    (idleAsToWord : Kind → Prop)
    (augustine : ∀ t, sinceCreation t → contemplates t)
    (activity : ∀ t, contemplates t → ¬ idleAsToWord t)
    : ¬ (∃ t, sinceCreation t ∧ idleAsToWord t) := by
  rintro ⟨t,c,idle⟩
  exact activity _ (augustine _ c) idle

/-- ST I. 58.1, co. A student, a trained scholar and one considering a result. -/
theorem acquiring_a_science_and_exercising_an_already_acquired_science_are_two_distinct_transitions
    (Kind : Type)
    (untrained trained considering : Kind)
    (possesses attends : Kind → Prop)
    (initial : ¬ possesses untrained)
    (habit : possesses trained ∧ ¬ attends trained)
    (exercise : possesses considering ∧ attends considering)
    : (untrained ≠ trained ∧ trained ≠ considering) ∧ ¬ (∀ t, possesses t → attends t) := by
  exact ⟨⟨fun e => initial (e.symm ▸ habit.1),fun e => habit.2 (e.symm ▸ exercise.2)⟩,fun all => habit.2 (all _ habit.1)⟩

/-- ST I. 58.1, co. Natural forms and a new illumination. -/
theorem a_connaturally_possessed_form_precludes_an_initial_lack_while_later_disclosure_can_supply_a_previously_unknown_mystery
    (Kind : Type)
    (early later : Kind)
    (existsAt naturalForm knowsMystery : Kind → Prop)
    (natural : ∀ t, existsAt t → naturalForm t)
    (earlyCase : existsAt early ∧ ¬ knowsMystery early)
    (laterCase : existsAt later ∧ knowsMystery later)
    : ¬ (∃ s t, existsAt s ∧ existsAt t ∧ ¬ naturalForm s ∧ naturalForm t) ∧ (naturalForm early ∧ ¬ knowsMystery early) ∧ (naturalForm later ∧ knowsMystery later) := by
  have n := an_actually_possessed_natural_knowledge_has_no_prior_stage_of_its_absence_from_the_knower Kind existsAt naturalForm natural
  exact ⟨n,⟨natural _ earlyCase.1,earlyCase.2⟩,natural _ laterCase.1,laterCase.2⟩

/-- ST I. 58.1, co. Why the object of beatitude is exceptional. -/
theorem an_angel_can_omit_attention_to_a_connaturally_known_object_while_remaining_in_actual_beatific_contemplation
    (Person Kind : Type)
    (word thing : Person)
    (now : Kind)
    (blessed : Kind → Prop)
    (possessed attends : Person → Kind → Prop)
    (occasion : blessed now)
    (beatific : ∀ t, blessed t → attends word t)
    (accrual : ∀ p t, attends p t → possessed p t)
    (natural : possessed thing now ∧ ¬ attends thing now)
    : (possessed word now ∧ attends word now) ∧ (possessed thing now ∧ ¬ attends thing now) ∧ word ≠ thing := by
  have w := habitual_science_and_uninterrupted_vision Person Kind word blessed possessed attends beatific accrual now occasion
  exact ⟨w,natural,fun e => natural.2 (e ▸ w.2)⟩

/-- ST I. 58.1, ad 1 Movement of what is already complete. -/
theorem a_complete_exercise_called_movement_need_not_be_a_process_still_awaiting_its_end
    (Kind : Type)
    (understanding building : Kind)
    (calledMotion attained : Kind → Prop)
    (cognition : calledMotion understanding ∧ attained understanding)
    (change : calledMotion building ∧ ¬ attained building)
    : understanding ≠ building ∧ ¬ (∀ x, calledMotion x → ¬ attained x) ∧ ¬ (∀ x, calledMotion x → attained x) := by
  exact ⟨fun e => change.2 (e ▸ cognition.2),fun all => all _ cognition.1 cognition.2,fun all => change.2 (all _ change.1)⟩

/-- ST I. 58.1, ad 2 Desire sustaining enjoyment. -/
theorem satisfaction_without_weariness_can_retain_desire_for_the_very_vision_currently_enjoyed
    (Kind : Type)
    (vision : Kind)
    (enjoys desires tiresOf lacks : Kind → Prop)
    (fullness : enjoys vision ∧ desires vision)
    (possession : ∀ x, enjoys x → ¬ lacks x)
    (livingDesire : ∀ x, enjoys x → desires x → ¬ tiresOf x)
    : (desires vision ∧ ¬ tiresOf vision ∧ ¬ lacks vision) ∧ ¬ (∀ x, desires x → lacks x) := by
  have n := possession _ fullness.1
  exact ⟨⟨fullness.2,livingDesire _ fullness.1 fullness.2,n⟩,fun all => n (all _ fullness.2)⟩

/-- ST I. 58.1, ad 2 Another object for the desire. -/
theorem desire_for_a_yet_undisclosed_detail_is_compatible_with_current_vision_of_the_word
    (Kind : Type)
    (word detail : Kind)
    (seenNow desired seenLater : Kind → Prop)
    (present : seenNow word)
    (later : desired detail ∧ ¬ seenNow detail ∧ seenLater detail)
    : (seenNow word ∧ desired detail ∧ seenLater detail) ∧ word ≠ detail ∧ ¬ (∀ x, desired x → seenNow x) := by
  exact ⟨⟨present,later.1,later.2.2⟩,fun e => later.2.1 (e ▸ present),fun every => later.2.1 (every _ later.1)⟩

/-- ST I. 58.1, ad 3 Potency accompanied by act. -/
theorem the_presence_of_a_created_capacity_can_be_permanent_without_an_interval_of_bare_unactualized_power
    (Kind : Type)
    (now : Kind)
    (existsAt hasCapacity hasForm : Kind → Prop)
    (present : existsAt now)
    (ability : ∀ t, existsAt t → hasCapacity t)
    (actuality : ∀ t, existsAt t → hasForm t)
    : (hasCapacity now ∧ hasForm now) ∧ ¬ (∃ t, existsAt t ∧ hasCapacity t ∧ ¬ hasForm t) := by
  exact ⟨⟨ability _ present,actuality _ present⟩,fun h => by obtain ⟨t,e,_,n⟩ := h; exact n (actuality _ e)⟩

end Aquinas.Prima
