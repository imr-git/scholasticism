import Scholasticism.Aquinas.ModesOfPresenceAndUbiquity

namespace Aquinas.Prima

/-- ST I. 9.1, arg. 1 Augustine’s self-moving creator. -/
theorem an_atemporal_operation_would_still_be_change_on_the_objectors_unrestricted_definition
    (Kind : Type)
    (act : Kind)
    (selfMotion strictChange temporal : Kind → Prop)
    (augustine : selfMotion act ∧ ¬ temporal act)
    (strict : ∀ k, selfMotion k → strictChange k)
    : ∃ k, strictChange k ∧ ¬ temporal k := ⟨act,strict _ augustine.1,augustine.2⟩

/-- ST I. 9.1, arg. 2 Wisdom’s mobility. -/
theorem identity_with_wisdom_transmits_mobility_only_in_the_sense_in_which_wisdom_is_called_mobile
    (Kind : Type)
    (god wisdom : Kind)
    (mobile : Kind → Prop)
    (scripture : mobile wisdom)
    (identity : god = wisdom)
    : mobile god := identity.symm ▸ scripture

/-- ST I. 9.1, arg. 3 The promise in James. -/
theorem a_literal_reading_of_drawing_near_would_imply_a_change_in_the_one_who_approaches
    (humanApproach divineApproach localMotion : Prop)
    (response : humanApproach → divineApproach)
    (believer : humanApproach)
    (literal : divineApproach → localMotion)
    : divineApproach ∧ localMotion := ⟨response believer,literal (response believer)⟩

/-- ST I. 9.1, s. c. Malachi’s first-person testimony. -/
theorem the_testimony_of_malachi_excludes_every_instance_of_proper_divine_change
    (Kind : Type)
    (properChange occurs : Kind → Prop)
    (malachi : ¬ (∃ k, properChange k ∧ occurs k))
    : ∀ k, occurs k → ¬ properChange k := fun k event changed => malachi ⟨k,changed,event⟩

/-- ST I. 9.1, co. The second argument from simplicity. -/
theorem a_persistent_subject_and_a_changed_determination_require_distinguishable_respects
    (Kind : Type)
    (substance color : Kind)
    (retained : Kind → Prop)
    (change composite : Prop)
    (persistence : change → retained substance ∧ ¬ retained color)
    (analysis : change → substance ≠ color → composite)
    (simplicity : ¬ composite)
    : ¬ change := by intro h; obtain ⟨same,different⟩ := persistence h; exact simplicity (analysis h (fun e => different (e ▸ same)))

/-- ST I. 9.1, co. The third argument from fullness. -/
theorem fullness_of_perfection_excludes_every_acquisition_of_a_previously_lacking_act
    (Kind : Type)
    (present acquires : Kind → Prop)
    (change : Prop)
    (gain : change → (∃ k, acquires k ∧ ¬ present k))
    (fullness : ∀ k, present k)
    : ¬ change := by intro h; obtain ⟨k,_,absent⟩ := gain h; exact absent (fullness k)

/-- ST I. 9.1, ad 1 Augustine’s usage and the Platonic sense of movement. -/
theorem calling_understanding_an_operation_does_not_introduce_an_unactualized_perfection
    (Kind : Type)
    (act : Kind)
    (operating changed unrealized : Kind → Prop)
    (selfKnowledge : operating act)
    (motion : ∀ k, changed k → unrealized k)
    (pure : ∀ k, ¬ unrealized k)
    : operating act ∧ ¬ (∃ k, changed k) := ⟨selfKnowledge,pure_act_excludes_every_change Kind changed unrealized motion pure⟩

/-- ST I. 9.1, ad 2 The rays and the works of an artisan. -/
theorem graded_communication_of_a_likeness_is_compatible_with_one_unchanged_source
    (Kind : Type)
    (higher lower : Kind)
    (share : Kind → Nat)
    (sourceBefore sourceAfter : Nat)
    (grades : share lower < share higher)
    (fixed : sourceBefore = sourceAfter)
    : share lower ≠ share higher ∧ sourceBefore = sourceAfter := ⟨Nat.ne_of_lt grades,fixed⟩

/-- ST I. 9.1, ad 3 Entering and leaving a house. -/
theorem a_change_in_reception_is_enough_for_the_metaphor_of_divine_approach
    (Kind : Type)
    (before after : Kind)
    (receives : Kind → Prop)
    (sourceAt : Kind → Nat)
    (earlier : ¬ receives before)
    (later : receives after)
    (same : sourceAt before = sourceAt after)
    : before ≠ after ∧ sourceAt before = sourceAt after := ⟨fun e => earlier (e.symm ▸ later),same⟩

/-- ST I. 9.2, arg. 1 The scope of the claim in the Metaphysics. -/
theorem matter_as_a_condition_of_all_mutability_would_make_an_immaterial_creature_completely_stable
    (Kind : Type)
    (spirit : Kind)
    (created material mutable : Kind → Prop)
    (creature : created spirit ∧ ¬ material spirit)
    (aristotle : ∀ k, mutable k → material k)
    : ∃ k, created k ∧ ¬ mutable k := ⟨spirit,creature.1,fun h => creature.2 (aristotle _ h)⟩

/-- ST I. 9.2, arg. 2 The blessed and the terminus of motion. -/
theorem attainment_of_the_final_end_excludes_all_motion_only_if_every_motion_seeks_that_unattained_end
    (Kind : Type)
    (blessed : Kind)
    (attained moving : Kind → Prop)
    (endReached : attained blessed)
    (unfulfilled : ∀ k, moving k → ¬ attained k)
    : ¬ moving blessed := fun h => unfulfilled _ h endReached

/-- ST I. 9.2, arg. 3 The Book of Six Principles. -/
theorem the_invariable_form_is_a_created_counterexample_if_the_predicate_is_taken_without_qualification
    (Kind : Type)
    (form : Kind)
    (created varies mutable : Kind → Prop)
    (formCase : created form ∧ ¬ varies form)
    (variation : ∀ k, mutable k → varies k)
    : ∃ k, created k ∧ ¬ mutable k := ⟨form,formCase.1,fun h => formCase.2 (variation _ h)⟩

/-- ST I. 9.2, s. c. Augustine on the nature of good. -/
theorem augustines_creation_from_nothing_excludes_the_creature_from_the_class_of_absolutely_immutable_beings
    (Kind : Type)
    (god : Kind)
    (fromNothing mutable : Kind → Prop)
    (division : ∀ k, k ≠ god → fromNothing k)
    (augustine : ∀ k, fromNothing k → mutable k)
    : ∀ k, ¬ mutable k → k = god := fun k fixed => Classical.byContradiction (fun d => fixed (augustine _ (division _ d)))

/-- ST I. 9.2, co. Corruptible and celestial bodies in the stated physics. -/
theorem susceptibility_to_a_missing_determination_distinguishes_the_kinds_of_bodily_change
    (Kind : Type)
    (earth heaven : Kind)
    (losesForm movesPlace : Kind → Prop)
    (ordinary : losesForm earth)
    (celestial : ¬ losesForm heaven ∧ movesPlace heaven)
    : (∃ k, losesForm k) ∧ ¬ (∀ k, movesPlace k → losesForm k) := ⟨⟨earth,ordinary⟩,fun all => celestial.1 (all _ celestial.2)⟩

/-- ST I. 9.2, co. Dionysius and John of Damascus on created spirits. -/
theorem finite_angelic_power_leaves_room_for_a_new_application_without_natural_corruption
    (Kind : Type)
    (wayfarer : Kind)
    (persists canChoose actsEarlier actsLater : Kind → Prop)
    (incorporeal : persists wayfarer)
    (way : canChoose wayfarer)
    (place : ¬ actsEarlier wayfarer ∧ actsLater wayfarer)
    : ∃ k, persists k ∧ canChoose k ∧ ¬ actsEarlier k ∧ actsLater k := ⟨wayfarer,incorporeal,way,place⟩

/-- ST I. 9.2, ad 1 Two scopes of a condition on matter. -/
theorem a_material_condition_on_intrinsic_change_leaves_external_dependence_open
    (Kind : Type)
    (spirit : Kind)
    (intrinsic depends : Kind → Prop)
    (substance : ¬ intrinsic spirit)
    (conservation : depends spirit)
    : ¬ (∀ k, depends k → intrinsic k) := fun all => substance (all _ conservation)

/-- ST I. 9.2, ad 2 A confirmed angel. -/
theorem confirmation_of_the_angelic_will_leaves_change_of_place_open
    (Kind : Type)
    (angel : Kind)
    (stableBeing fixedChoice changesPlace : Kind → Prop)
    (natural : stableBeing angel)
    (gift : fixedChoice angel)
    (localVariation : changesPlace angel)
    : (stableBeing angel ∧ fixedChoice angel) ∧ ¬ (∀ k, fixedChoice k → ¬ changesPlace k) := ⟨⟨natural,gift⟩,fun all => all _ gift localVariation⟩

/-- ST I. 9.2, ad 3 Form as what something is by. -/
theorem one_subject_can_change_its_form_without_the_form_being_a_subject_of_alteration
    (Kind : Type)
    (form subject : Kind)
    (earlier later : Kind → Kind → Prop)
    (subjectOfVariation : Kind → Prop)
    (once : earlier subject form)
    (subsequently : ¬ later subject form)
    (formAsSuch : ¬ subjectOfVariation form)
    : (∃ k, earlier k form ∧ ¬ later k form) ∧ ¬ subjectOfVariation form := ⟨⟨subject,once,subsequently⟩,formAsSuch⟩

end Aquinas.Prima
