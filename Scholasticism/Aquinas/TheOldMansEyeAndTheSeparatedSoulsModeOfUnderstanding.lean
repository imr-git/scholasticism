import Scholasticism.Aquinas.TheFirstCauseOfKnowingAndTheFirstThingKnown

namespace Aquinas.Prima

/-- ST I. 89.1, arg. 1 Aristotle’s old man and the eye of a young man. -/
theorem the_variation_of_sight_with_the_condition_of_the_eye_can_locate_the_loss_in_its_instrument
    (State : Type)
    (impaired restored : State)
    (eyeSound subjectRemains sees : State → Prop)
    (same : subjectRemains impaired ∧ subjectRemains restored)
    (vision : ∀ s, subjectRemains s → (sees s ↔ eyeSound s))
    (changes : ¬ eyeSound impaired ∧ eyeSound restored)
    : (¬ sees impaired ∧ sees restored) ∧ (subjectRemains impaired ∧ subjectRemains restored) ∧ impaired ≠ restored := by
  have no := fun h => changes.1 ((vision _ same.1).mp h)
  exact ⟨⟨no,(vision _ same.2).mpr changes.2⟩,same,fun eq => changes.1 (eq.symm ▸ changes.2)⟩

/-- ST I. 89.1, arg. 2 The loss of imagination. -/
theorem a_sensory_requirement_for_embodied_thought_extends_to_the_separate_state_only_if_the_requirement_is_state_independent
    (State : Type)
    (disturbed apart : State)
    (needsImage hasImage thinks : State → Prop)
    (obstruction : needsImage disturbed ∧ ¬ hasImage disturbed)
    (rule : ∀ s, needsImage s → thinks s → hasImage s)
    (separate : thinks apart ∧ ¬ hasImage apart)
    : ¬ thinks disturbed ∧ ¬ needsImage apart ∧ ¬ (∀ s, thinks s → hasImage s) := by
  exact ⟨fun h => obstruction.2 (rule _ obstruction.1 h),fun h => separate.2 (rule _ h separate.1),fun law => separate.2 (law _ separate.1)⟩

/-- ST I. 89.1, arg. 3 Four proposed sources of knowledge. -/
theorem the_objections_four_proposed_sources_of_intelligible_species_require_a_distinct_exclusion_in_the_case_of_a_child
    (innate newlyAbstracted stored infused understands grace naturalKnowledge : Prop)
    (sources : understands → innate ∨ newlyAbstracted ∨ stored ∨ infused)
    (child : ¬ innate ∧ ¬ newlyAbstracted ∧ ¬ stored)
    (restriction : grace → ¬ naturalKnowledge)
    : (understands → infused) ∧ ((infused → grace) → naturalKnowledge → ¬ understands) := by
  have needed : understands → infused := by
    intro h
    rcases sources h with x|x|x|x
    · exact (child.1 x).elim
    · exact (child.2.1 x).elim
    · exact (child.2.2 x).elim
    · exact x
  exact ⟨needed,fun all nat h => restriction (all (needed h)) nat⟩

/-- ST I. 89.1, s. c. The force of the conditional in On the Soul I.1. -/
theorem aristotles_separability_test_yields_an_operation_proper_to_the_soul_given_actual_separability
    (Act : Type)
    (thought : Act)
    (proper : Act → Prop)
    (separable : Prop)
    (aristotle : (¬ (∃ a, proper a)) → ¬ separable)
    (actual : separable)
    (candidates : ∀ a, proper a → a = thought)
    : proper thought ∧ (∃ a, proper a) := by
  classical
  have existsAct : ∃ a, proper a := by by_contra none; exact aristotle none actual
  obtain ⟨x,h⟩ := existsAct
  exact ⟨candidates _ h ▸ h,⟨x,h⟩⟩

/-- ST I. 89.1, co. Why removal of an impediment does not settle the question. -/
theorem treating_the_body_only_as_a_hindrance_to_the_soul_would_leave_the_good_of_the_body_as_the_only_benefit_of_union
    (Course : Type)
    (union alone : Course)
    (bodilyGood soulGood : Course → Nat)
    (body : bodilyGood alone < bodilyGood union)
    (proposed : soulGood union < soulGood alone)
    (forForm : (bodilyGood alone < bodilyGood union → soulGood alone ≤ soulGood union))
    : False := by
  have contrary := forForm body
  omega

/-- ST I. 89.1, co. The same soul in two states. -/
theorem an_unchanged_nature_can_support_two_operating_modes_when_union_changes_the_subjects_mode_of_being
    (State Nature Mode : Type)
    (joined apart : State)
    (essence : State → Nature)
    (beingMode actionMode : State → Mode)
    (follows : Mode → Mode)
    (persists : essence joined = essence apart)
    (consequence : ∀ s, actionMode s = follows (beingMode s))
    (distinct : follows (beingMode joined) ≠ follows (beingMode apart))
    : (essence joined = essence apart ∧ actionMode joined ≠ actionMode apart) ∧ ¬ (∀ s t, essence s = essence t → actionMode s = actionMode t) := by
  have diff : actionMode joined ≠ actionMode apart := fun eq => distinct ((consequence joined).symm.trans (eq.trans (consequence apart)))
  exact ⟨⟨persists,diff⟩,fun same => diff (same _ _ persists)⟩

/-- ST I. 89.1, co. Receiving a general lesson and receiving particular examples. -/
theorem the_more_universal_representation_can_be_less_instructive_for_a_learner_who_cannot_distinguish_its_instances
    (Object Sign : Type)
    (first second : Object)
    (general particular : Object → Sign)
    (different : first ≠ second)
    (generality : general first = general second)
    (examples : particular first ≠ particular second)
    : (¬ (∃ f : Sign → Object, ∀ x, f (general x) = x)) ∧ particular first ≠ particular second := by
  refine ⟨?_,examples⟩
  rintro ⟨f,h⟩
  exact different ((h _).symm.trans ((congrArg f generality).trans (h _)))

/-- ST I. 89.1, co. The rays from one center and the rank of human cognition. -/
theorem the_absolute_rank_of_two_ways_of_understanding_does_not_determine_their_relative_benefit_for_the_lowest_intellect
    (Route : Type)
    (sensory apart : Route)
    (dignity humanPrecision : Route → Nat)
    (superior : dignity sensory < dignity apart)
    (recipient : humanPrecision apart < humanPrecision sensory)
    : sensory ≠ apart ∧ ¬ (∀ x y, dignity x < dignity y → humanPrecision x ≤ humanPrecision y) := by
  refine ⟨fun eq => (Nat.lt_irrefl _) (eq ▸ superior),?_⟩
  intro preserve
  have contrary := preserve _ _ superior
  omega

/-- ST I. 89.1, co. The positive conclusion. -/
theorem the_capacity_for_understanding_without_a_bodily_organ_preserves_the_reason_for_natural_union
    (State : Type)
    (apart joined : State)
    (separated receives understands usesOrgan : State → Prop)
    (precision : State → Nat)
    (apartCase : separated apart)
    (communication : ∀ x, separated x → receives x)
    (exercise : ∀ x, receives x → understands x)
    (organ : ∀ x, separated x → ¬ usesOrgan x)
    (better : precision apart < precision joined)
    : (understands apart ∧ ¬ usesOrgan apart) ∧ precision apart < precision joined ∧ ¬ (∀ x, understands x → usesOrgan x) := by
  have h := separation_allows_understanding_without_the_bodily_image State apart separated receives understands usesOrgan apartCase communication exercise organ
  exact ⟨h,better,fun all => h.2 (all _ h.1)⟩

/-- ST I. 89.1, ad 1 Two ways Aquinas reads Aristotle. -/
theorem loss_of_the_composites_operation_is_compatible_with_an_intellectual_operation_of_the_separated_subject
    (Operation : Type)
    (embodied separate : Operation)
    (needsOrgan possible : Operation → Prop)
    (organLoss : ∀ t, needsOrgan t → ¬ possible t)
    (one : needsOrgan embodied)
    (independentCase : possible separate)
    : (¬ possible embodied ∧ ¬ needsOrgan separate) ∧ ¬ (∀ t, ¬ possible t) := by
  exact ⟨⟨organLoss _ one,fun h => organLoss _ h independentCase⟩,fun all => all _ independentCase⟩

/-- ST I. 89.1, ad 2 The second objection shares the restriction. -/
theorem the_application_to_disturbed_imagination_has_the_same_restricted_scope_as_the_alternative_reply_about_images
    (State : Type)
    (disturbed apart : State)
    (needsImage hasImage thinks : State → Prop)
    (obstruction : needsImage disturbed ∧ ¬ hasImage disturbed)
    (rule : ∀ s, needsImage s → thinks s → hasImage s)
    (separate : thinks apart ∧ ¬ hasImage apart)
    : (¬ thinks disturbed ∧ thinks apart) ∧ ¬ (∀ s, thinks s → hasImage s) := by
  have h := a_sensory_requirement_for_embodied_thought_extends_to_the_separate_state_only_if_the_requirement_is_state_independent State disturbed apart needsImage hasImage thinks obstruction rule separate
  exact ⟨⟨h.1,separate.1⟩,h.2.2⟩

/-- ST I. 89.1, ad 3 The Creator of both lights. -/
theorem divine_authorship_of_natural_light_and_of_grace_does_not_identify_every_received_species_as_an_effect_of_special_grace
    (Form : Type)
    (received : Form)
    (fromGod naturallyGiven specialGrace retained : Form → Prop)
    (communication : fromGod received ∧ naturallyGiven received)
    (distinction : ∀ f, naturallyGiven f → ¬ specialGrace f)
    (child : ¬ retained received)
    : (fromGod received ∧ ¬ specialGrace received) ∧ ¬ retained received ∧ ¬ (∀ f, fromGod f → specialGrace f) := by
  have h := distinction _ communication.2
  exact ⟨⟨communication.1,h⟩,child,fun all => h (all _ communication.1)⟩

end Aquinas.Prima
