import Scholasticism.Aquinas.TheNecessityOfAConditionalAndTheVariationOfItsCauses

namespace Aquinas.Prima

/-- ST I. 116.4, arg. 1 What Boethius’s enumeration covers. -/
theorem a_list_containing_the_heavens_elements_living_things_and_human_actions_still_requires_an_exhaustion_premise_to_cover_every_effect
    (Effect : Type)
    (firstCreation : Effect)
    (listed mediated : Effect → Prop)
    (samples : ∀ x, listed x → mediated x)
    (direct : ¬ mediated firstCreation)
    : ¬ listed firstCreation ∧ ¬ (∀ x, listed x) ∧ ¬ (∀ x, mediated x) := by
  exact ⟨fun h => direct (samples _ h),fun all => direct (samples _ (all _)),fun all => direct (all _)⟩

/-- ST I. 116.4, arg. 2 God wills what causes accomplish. -/
theorem dependence_of_every_effect_on_the_divine_will_implies_universal_fate_only_if_every_such_effect_is_mediated
    (Effect : Type)
    (creation : Effect)
    (willed throughMeans fated : Effect → Prop)
    (universal : ∀ x, willed x)
    (firstEffect : ¬ throughMeans creation)
    (meaning : ∀ x, fated x → throughMeans x)
    : (willed creation ∧ ¬ fated creation) ∧ ¬ (∀ x, willed x → fated x) := by
  have n : ¬ fated creation := fun h => firstEffect (meaning _ h)
  exact ⟨⟨universal _,n⟩,fun all => n (all _ (universal _))⟩

/-- ST I. 116.4, arg. 3 The direction of Boethius’s definition. -/
theorem a_disposition_in_movable_subjects_does_not_require_that_every_movable_subject_receive_it
    (Creature : Type)
    (subject : Creature)
    (mutable underThisOrder : Creature → Prop)
    (definitionOfFate : ∀ x, underThisOrder x → mutable x)
    (created : mutable subject)
    (direct : ¬ underThisOrder subject)
    : (∃ x, mutable x ∧ ¬ underThisOrder x) ∧ ¬ (∀ x, mutable x ↔ underThisOrder x) ∧ (∀ x, underThisOrder x → mutable x) := by
  exact ⟨⟨subject,created,direct⟩,fun all => direct ((all _).1 created),definitionOfFate⟩

/-- ST I. 116.4, s. c. Boethius’s proper inclusion. -/
theorem a_provided_effect_outside_the_fatal_series_makes_that_series_a_proper_part_of_the_provided_order
    (Effect : Type)
    (exception : Effect)
    (provided fated : Effect → Prop)
    (series : ∀ x, fated x → provided x)
    (beyond : provided exception ∧ ¬ fated exception)
    : (∀ x, fated x → provided x) ∧ (∃ x, provided x ∧ ¬ fated x) ∧ ¬ (∀ x, provided x → fated x) := by
  exact ⟨series,⟨exception,beyond⟩,fun all => beyond.2 (all _ beyond.1)⟩

/-- ST I. 116.4, co. Two immediate works. -/
theorem initial_creation_and_the_glorification_of_a_spiritual_creature_supply_two_instances_of_direct_provision_outside_the_created_series
    (Effect : Type)
    (creation glory : Effect)
    (immediate throughCreated fated provided : Effect → Prop)
    (both : immediate creation ∧ immediate glory)
    (separate : ∀ x, immediate x → ¬ throughCreated x)
    (execution : ∀ x, fated x → throughCreated x)
    (plan : ∀ x, immediate x → provided x)
    : (provided creation ∧ ¬ fated creation) ∧ (provided glory ∧ ¬ fated glory) ∧ ¬ (∀ x, provided x → fated x) := by
  have c := immediate_divine_production_lies_outside_the_series_of_created_causes Effect creation immediate throughCreated fated both.1 separate execution
  have g := immediate_divine_production_lies_outside_the_series_of_created_causes Effect glory immediate throughCreated fated both.2 separate execution
  exact ⟨⟨plan _ both.1,c⟩,⟨plan _ both.2,g⟩,fun all => c (all _ (plan _ both.1))⟩

/-- ST I. 116.4, co. Distance from the center. -/
theorem an_additional_required_intermediate_makes_a_course_depend_on_a_condition_absent_from_the_shorter_course
    (Route Means : Type)
    (near far : Route)
    (extra : Means)
    (required : Route → Means → Prop)
    (available : Means → Prop)
    (completed : Route → Prop)
    (more : required far extra ∧ ¬ required near extra)
    (absent : ¬ available extra)
    (need : ∀ r m, completed r → required r m → available m)
    : ¬ completed far ∧ far ≠ near ∧ ¬ (∀ r s m, required r m → required s m) := by
  exact ⟨fun h => absent (need _ _ h more.1),fun eq => more.2 (eq ▸ more.1),fun all => more.2 (all _ _ _ more.1)⟩

/-- ST I. 116.4, co. Two readings of the Boethian citation. -/
theorem omitting_the_words_about_stability_in_the_boethian_citation_leaves_the_argument_from_immediate_production_available
    (Effect : Type)
    (glory : Effect)
    (immediate mediated fated stable : Effect → Prop)
    (gift : immediate glory)
    (direct : ∀ e, immediate e → ¬ mediated e)
    (series : ∀ e, fated e → mediated e)
    : ¬ fated glory ∧ ((stable glory → ¬ fated glory) ∧ (¬ stable glory → ¬ fated glory)) := by
  have n := immediate_divine_production_lies_outside_the_series_of_created_causes Effect glory immediate mediated fated gift direct series
  exact ⟨n,fun _ => n,fun _ => n⟩

/-- ST I. 116.4, ad 1 The works in the enumeration. -/
theorem mediation_of_each_work_in_the_poetic_enumeration_suffices_to_place_each_listed_work_in_the_series
    (Work : Type)
    (creation : Work)
    (listed mediated fated : Work → Prop)
    (examples : ∀ w, listed w → mediated w)
    (series : ∀ w, mediated w ↔ fated w)
    (direct : ¬ mediated creation)
    : (∀ w, listed w → fated w) ∧ ¬ listed creation ∧ ¬ fated creation := by
  exact ⟨fun w h => (series _).1 (examples _ h),fun h => direct (examples _ h),fun h => direct ((series _).2 h)⟩

/-- ST I. 116.4, ad 2 Common origin and unequal extent. -/
theorem a_first_principle_with_an_immediate_effect_operates_beyond_what_depends_on_it_through_a_secondary_cause
    (Effect : Type)
    (direct ordinary : Effect)
    (subjectToWill subjectToSeries : Effect → Prop)
    (origin : ∀ x, subjectToSeries x → subjectToWill x)
    (regular : subjectToSeries ordinary)
    (exception : subjectToWill direct ∧ ¬ subjectToSeries direct)
    : (subjectToWill ordinary ∧ subjectToWill direct ∧ ordinary ≠ direct) ∧ ¬ (∀ x, subjectToWill x → subjectToSeries x) := by
  exact ⟨⟨origin _ regular,exception.1,fun eq => exception.2 (eq ▸ regular)⟩,fun all => exception.2 (all _ exception.1)⟩

/-- ST I. 116.4, ad 3 The changeability of the recipient and the mode of production. -/
theorem the_mutability_of_a_created_recipient_does_not_imply_that_a_mutable_agent_produced_it
    (Creature : Type)
    (recipient : Creature)
    (mutableOf mediated : Creature → Prop)
    (fromMutable : Creature → Creature → Prop)
    (canChange : mutableOf recipient)
    (immediate : ∀ a, ¬ fromMutable recipient a)
    (chain : ∀ x, mediated x → (∃ a, fromMutable x a))
    : (mutableOf recipient ∧ ¬ mediated recipient) ∧ ¬ (∀ x, mutableOf x → mediated x) := by
  have h : ¬ mediated recipient := fun hx => (chain _ hx).elim (fun a ha => immediate a ha)
  exact ⟨⟨canChange,h⟩,fun all => h (all _ canChange)⟩

end Aquinas.Prima
