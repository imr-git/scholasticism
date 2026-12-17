import Scholasticism.Aquinas.WhatTheParentGeneratesAndWhatTheCreatorGives

namespace Aquinas.Prima

/-- ST I. 118.3, arg. 1 Genesis 2:2 and the continuing work. -/
theorem reading_the_seventh_days_rest_as_the_end_of_every_divine_operation_conflicts_with_the_continuing_work_in_john
    (Work : Type)
    (latest : Work)
    (later divine newKind : Work → Prop)
    (continued : later latest ∧ divine latest)
    (rest : ∀ w, later w → ¬ newKind w)
    : (divine latest ∧ ¬ newKind latest) ∧ ¬ (∀ w, later w → ¬ divine w) := by
  exact ⟨⟨continued.2,rest _ continued.1⟩,fun all => all _ continued.1 continued.2⟩

/-- ST I. 118.3, arg. 2 Completeness of the universe. -/
theorem adding_a_new_individual_of_a_represented_spiritual_kind_preserves_completion_of_the_original_kinds
    (Individual Species : Type)
    (first later : Individual)
    (kind : Individual → Species)
    (original : Individual → Prop)
    (before : original first ∧ ¬ original later)
    (likeness : kind first = kind later)
    : first ≠ later ∧ (∃ x, original x ∧ kind x = kind later) ∧ ¬ (∀ x y, kind x = kind y → (original x ↔ original y)) := by
  exact ⟨fun eq => before.2 (eq ▸ before.1),⟨first,before.1,likeness⟩,fun all => before.2 ((all _ _ likeness).1 before.1)⟩

/-- ST I. 118.3, arg. 3 The proposed symmetry of the ends. -/
theorem survival_after_the_body_is_lost_does_not_entail_existence_before_the_body_was_given
    (Time : Type)
    (prior later : Time)
    (soul body : Time → Prop)
    (before : ¬ soul prior ∧ ¬ body prior)
    (after : soul later ∧ ¬ body later)
    : (soul later ∧ ¬ body later ∧ ¬ soul prior) ∧ ¬ ((soul later ∧ ¬ body later) → (soul prior ∧ ¬ body prior)) := by
  exact ⟨⟨after.1,after.2,before.1⟩,fun transfer => before.1 (transfer after).1⟩

/-- ST I. 118.3, s. c. The shorter citation and the fuller Gennadius. -/
theorem gennadiuss_formation_condition_places_this_souls_creation_at_its_infusion_and_after_the_common_beginning
    (Human : Type)
    (child : Human)
    (beginning : Nat)
    (formed infused created : Human → Nat)
    (bodyFromParents soulFromParents direct : Human → Prop)
    (later : beginning < formed child)
    (ready : ∀ p, formed p ≤ infused p)
    (same : ∀ p, created p = infused p)
    (descent : bodyFromParents child)
    (origin : direct child)
    (fresh : ∀ p, direct p → ¬ soulFromParents p)
    : (created child = infused child ∧ formed child ≤ created child ∧ beginning < created child) ∧ ¬ (∀ p, created p = beginning) ∧ ¬ soulFromParents child := by
  have h := Lombard.creation_at_infusion_excludes_both_precreation_at_a_common_beginning_and_propagation_alongside_the_body child beginning formed infused created bodyFromParents soulFromParents direct later ready same descent origin fresh
  exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- ST I. 118.3, co. An accidental union and the constitution of a human being. -/
theorem the_accidental_union_hypothesis_cannot_preserve_both_the_substantial_unity_of_the_human_being_and_the_distinction_between_soul_and_person
    (Accidental Aggregate SoulAlone : Prop)
    (alternatives : Accidental → Aggregate ∨ SoulAlone)
    (oneHuman : ¬ Aggregate)
    (whole : ¬ SoulAlone)
    : ¬ Accidental ∧ ¬ (Aggregate ∨ SoulAlone) := by
  have n : ¬ (Aggregate ∨ SoulAlone) := fun h => h.elim oneHuman whole
  exact ⟨fun h => n (alternatives h),n⟩

/-- ST I. 118.3, co. Why natural union bears on the first creation. -/
theorem a_separately_created_human_soul_would_lack_the_natural_completion_presupposed_in_the_first_institution
    (Being : Type)
    (soul : Being)
    (beforeUnion complete originallyWhole : Being → Prop)
    (first : originallyWhole soul)
    (fitting : ∀ x, originallyWhole x → complete x)
    (missing : ∀ x, beforeUnion x → ¬ complete x)
    : (complete soul ∧ ¬ beforeUnion soul) ∧ ¬ (∀ x, originallyWhole x → beforeUnion x) := by
  have n := prior_disembodied_existence_conflicts_with_the_first_integrity_of_human_nature Being soul beforeUnion complete originallyWhole first fitting missing
  exact ⟨⟨fitting _ first,n⟩,fun all => n (all _ first)⟩

/-- ST I. 118.3, co. The proposed voluntary descent. -/
theorem neither_an_uncaused_new_preference_nor_two_uncoordinated_choices_explains_this_particular_union
    (Occasion : Type)
    (first second : Occasion)
    (seeks generates : Occasion → Prop)
    (choice : seeks first ∧ ¬ generates first)
    (generation : generates second ∧ ¬ seeks second)
    : (∃ t, seeks t) ∧ (∃ t, generates t) ∧ first ≠ second ∧ ¬ (∀ t, seeks t → generates t) := by
  exact ⟨⟨first,choice.1⟩,⟨second,generation.1⟩,fun eq => choice.2 (eq ▸ generation.1),fun all => choice.2 (all _ choice.1)⟩

/-- ST I. 118.3, co. The remaining involuntary alternative. -/
theorem imposing_union_on_an_unwilling_soul_for_which_it_is_unnatural_would_make_embodiment_a_penalty_on_the_proposed_account
    (Soul : Type)
    (firstSoul : Soul)
    (united rejects unnatural violent penal : Soul → Prop)
    (first : united firstSoul)
    (imposed : ∀ s, united s → rejects s → unnatural s → violent s)
    (sanction : ∀ s, violent s → penal s)
    (innocent : ¬ penal firstSoul)
    : ¬ (rejects firstSoul ∧ unnatural firstSoul) ∧ ¬ violent firstSoul := by
  have n : ¬ violent firstSoul := fun h => innocent (sanction _ h)
  exact ⟨fun h => n (imposed _ first h.1 h.2),n⟩

/-- ST I. 118.3, ad 1 John 5:17 and the first soul. -/
theorem the_creation_of_another_soul_of_adams_kind_can_belong_to_continuing_divine_work_after_the_first_institution
    (Work : Type)
    (adam later : Work)
    (occurs governed newKind : Work → Prop)
    (kind : Work → Nat)
    (event : occurs later ∧ governed later)
    (rest : ∀ x, occurs x → ¬ newKind x)
    (likeness : kind later = kind adam)
    (distinct : later ≠ adam)
    : (governed later ∧ ¬ newKind later) ∧ (kind later = kind adam ∧ later ≠ adam) ∧ ¬ (∀ x, governed x → newKind x) := by
  have h := rest_from_instituting_a_new_kind_can_coexist_with_continuing_to_govern_its_propagation Work later occurs governed newKind event rest
  exact ⟨h.1,⟨likeness,distinct⟩,h.2⟩

/-- ST I. 118.3, ad 2 Two counts. -/
theorem adding_one_individual_to_the_population_can_leave_the_number_of_species_unchanged
    (Individual Species : Type)
    (first newcomer : Individual)
    (kind : Individual → Species)
    (original : Individual → Prop)
    (old : original first)
    (joins : ¬ original newcomer)
    (same : kind newcomer = kind first)
    : (∃ x, (original x ∨ x = newcomer) ∧ ¬ original x) ∧ (∀ k, (∃ x, (original x ∨ x = newcomer) ∧ kind x = k) ↔ (∃ x, original x ∧ kind x = k)) := by
  refine ⟨⟨newcomer,Or.inr rfl,joins⟩,?_⟩
  intro k
  constructor
  · rintro ⟨x,h,hk⟩
    rcases h with known | rfl
    · exact ⟨x,known,hk⟩
    · exact ⟨first,old,same.symm.trans hk⟩
  · rintro ⟨x,h,hk⟩
    exact ⟨x,Or.inl h,hk⟩

/-- ST I. 118.3, ad 3 Why the two ends differ. -/
theorem a_separation_resulting_from_bodily_death_does_not_supply_a_reason_to_begin_the_divine_work_with_a_separated_soul
    (Stage : Type)
    (creation death : Stage)
    (corrupted survives intendedInitially : Stage → Prop)
    (beginning : intendedInitially creation ∧ ¬ corrupted creation)
    (endState : corrupted death ∧ survives death)
    : (survives death ∧ creation ≠ death) ∧ ¬ (∀ s, survives s → (corrupted s → corrupted creation)) := by
  exact ⟨⟨endState.2,fun eq => beginning.2 (eq ▸ endState.1)⟩,fun all => beginning.2 (all _ endState.2 endState.1)⟩

end Aquinas.Prima
