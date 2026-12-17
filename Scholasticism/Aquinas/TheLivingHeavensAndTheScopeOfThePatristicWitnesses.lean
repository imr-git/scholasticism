import Scholasticism.Aquinas.TheUsesOfDaylightSeasonsAndWeatherSigns

namespace Aquinas.Prima

/-- ST I. 70.3, arg. 1 The ornaments of the two regions. -/
theorem the_living_ornaments_of_a_lower_region_entail_a_living_luminary_only_if_nobility_requires_the_same_perfection_in_the_higher_region
    (Kind : Type)
    (star fish : Kind)
    (rank : Kind → Nat)
    (ornament living : Kind → Prop)
    (regions : rank fish < rank star)
    (furniture : ornament fish ∧ ornament star)
    (creatures : living fish)
    (comparison : ∀ x y, rank x < rank y → ornament x → ornament y → living x → living y)
    : living star ∧ fish ≠ star := by
  exact ⟨comparison _ _ regions furniture.1 furniture.2 creatures,fun e => (Nat.ne_of_lt regions) (congrArg rank e)⟩

/-- ST I. 70.3, arg. 2 An animal and a greater body. -/
theorem the_premise_that_living_substance_outranks_nonliving_substance_forces_stellar_life_only_under_one_unqualified_order
    (Kind : Type)
    (star animal : Kind)
    (living : Kind → Prop)
    (rank : Kind → Nat)
    (beast : living animal)
    (sky : rank animal < rank star)
    (rule : ∀ x y, living x → ¬ living y → rank y < rank x)
    : living star ∧ animal ≠ star := by
  classical
  exact ⟨Classical.byContradiction (fun n => (Nat.lt_asymm sky) (rule _ _ beast n)),fun e => (Nat.ne_of_lt sky) (congrArg rank e)⟩

/-- ST I. 70.3, arg. 3 The living effect and its cause. -/
theorem an_instrument_producing_a_living_effect_is_forced_to_be_alive_only_if_every_cause_must_have_that_life_in_its_own_right
    (Kind : Type)
    (sun animal : Kind)
    (living : Kind → Prop)
    (produces : Kind → Kind → Prop)
    (livingEffect : living animal)
    (ancient : produces sun animal)
    (likeness : ∀ x y, produces x y → living y → living x)
    : living sun ∧ (¬ living sun → ¬ (∀ x y, produces x y → living y → living x)) := by
  exact ⟨likeness _ _ ancient livingEffect,fun n all => n (all _ _ ancient livingEffect)⟩

/-- ST I. 70.3, arg. 4 What is internal to natural motion?. -/
theorem identifying_an_intrinsic_source_of_natural_motion_with_its_apprehending_mover_requires_a_uniqueness_premise
    (Kind : Type)
    (internal mover : Kind)
    (principle intrinsic apprehends : Kind → Prop)
    (nature : principle internal ∧ intrinsic internal)
    (agency : principle mover ∧ apprehends mover)
    (same : ∀ x y, principle x → principle y → x = y)
    : (intrinsic mover ∧ apprehends mover) ∧ internal = mover := by
  have e := same _ _ nature.1 agency.1
  exact ⟨⟨e ▸ nature.2,agency.2⟩,e⟩

/-- ST I. 70.3, arg. 5 The first movable is self-moving. -/
theorem classifying_the_first_movable_as_a_self_mover_yields_animation_given_the_objectors_restriction_of_self_motion_to_living_things
    (Kind : Type)
    (heaven : Kind)
    (first selfMoves animated : Kind → Prop)
    (cosmology : first heaven)
    (priority : ∀ x, first x → selfMoves x)
    (life : ∀ x, selfMoves x → animated x)
    : (selfMoves heaven ∧ animated heaven) ∧ (∀ x, first x → animated x) := by
  exact ⟨⟨priority _ cosmology,life _ (priority _ cosmology)⟩,fun x h => life _ (priority _ h)⟩

/-- ST I. 70.3, s. c. The heavens declare. -/
theorem the_heavens_can_declare_the_work_of_their_maker_without_the_heavens_themselves_having_sensation
    (Kind : Type)
    (sky : Kind)
    (beautiful reveals senses : Kind → Prop)
    (order : beautiful sky)
    (manifestation : ∀ x, beautiful x → reveals x)
    (damascene : ¬ senses sky)
    : (reveals sky ∧ ¬ senses sky) ∧ ¬ (∀ x, reveals x → senses x) := by
  have h := manifestation _ order
  exact ⟨⟨h,damascene⟩,fun all => damascene (all _ h)⟩

/-- ST I. 70.3, co. Anaxagoras, Plato, and Origen. -/
theorem an_ordered_stellar_course_satisfies_origens_argument_for_rational_obedience_only_under_his_premise_about_the_recipient_of_a_command
    (Kind : Type)
    (star : Kind)
    (ordered addressed understands obeys : Kind → Prop)
    (path : ordered star)
    (command : addressed star)
    (recipient : ∀ x, addressed x → understands x)
    (fulfillment : ∀ x, understands x → ordered x → obeys x)
    : (understands star ∧ obeys star) ∧ (¬ understands star → ¬ (∀ x, addressed x → understands x)) := by
  have h := recipient _ command
  exact ⟨⟨h,fulfillment _ h path⟩,fun n all => n (all _ command)⟩

/-- ST I. 70.3, co. The disputed verb in Jerome. -/
theorem the_suns_vivifying_other_things_and_its_being_a_living_animal_are_different_predicates_in_the_transmission_of_jeromes_commentary
    (Kind : Type)
    (sun plant : Kind)
    (alive : Kind → Prop)
    (vivifies : Kind → Kind → Prop)
    (growth : vivifies sun plant)
    (vitalEffect : ∀ x y, vivifies x y → alive y)
    (nonlivingCause : ¬ alive sun)
    : (alive plant ∧ ¬ alive sun) ∧ ¬ (∀ x y, vivifies x y → alive x) := by
  exact ⟨⟨vitalEffect _ _ growth,nonlivingCause⟩,fun all => nonlivingCause (all _ _ growth)⟩

/-- ST I. 70.3, co. Augustine leaves two questions open. -/
theorem augustines_question_about_stellar_rulers_splits_again_on_whether_their_presence_is_vital_union
    (Kind : Type)
    (vital byPresence : Kind)
    (ruler informs : Kind → Prop)
    (alternatives : ruler vital ∧ ruler byPresence)
    (difference : informs vital ∧ ¬ informs byPresence)
    : (vital ≠ byPresence ∧ (∃ s, ruler s ∧ informs s)) ∧ (∃ s, ruler s ∧ ¬ informs s) ∧ ¬ (∀ s, ruler s → informs s) := by
  exact ⟨⟨fun e => difference.2 (e ▸ difference.1),⟨_,alternatives.1,difference.1⟩⟩,⟨_,alternatives.2,difference.2⟩,fun all => difference.2 (all _ alternatives.2)⟩

end Aquinas.Prima
