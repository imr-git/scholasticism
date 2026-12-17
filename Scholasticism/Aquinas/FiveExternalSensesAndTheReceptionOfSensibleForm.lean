import Scholasticism.Aquinas.NutritionGrowthAndTheProductionOfAnotherLivingIndividual

namespace Aquinas.Prima

/-- ST I. 78.3, arg. 1 A proposed count by accidental categories. -/
theorem counting_every_kind_of_accident_would_require_a_proper_sense_even_for_one_that_cannot_stimulate_a_sense_in_its_own_right
    (Person Kind : Type)
    (feature : Kind)
    (accident stimulates : Kind → Prop)
    (proper : Person → Kind → Prop)
    (incidental : accident feature ∧ ¬ stimulates feature)
    (necessary : ∀ s x, proper s x → stimulates x)
    : (accident feature ∧ ¬ (∃ s, proper s feature)) ∧ ¬ (∀ x, accident x → (∃ s, proper s x)) := by
  have h : ¬ (∃ s, proper s feature) := fun ⟨s,k⟩ => incidental.2 (necessary _ _ k)
  exact ⟨⟨incidental.1,h⟩,fun all => h (all _ incidental.1)⟩

/-- ST I. 78.3, arg. 2 Magnitude, shape and color. -/
theorem a_common_sensible_counted_as_per_se_would_need_a_separate_sense_only_if_the_formal_object_were_always_proper_to_one_sense
    (Person Kind : Type)
    (sight touch : Person)
    (figure : Kind)
    (discerns : Person → Kind → Prop)
    (common : Kind → Prop)
    (shared : common figure ∧ discerns sight figure ∧ discerns touch figure)
    (different : sight ≠ touch)
    : (∃ x, common x ∧ discerns sight x ∧ discerns touch x) ∧ ¬ (∀ p q x, common x → discerns p x → discerns q x → p = q) := by
  exact ⟨⟨figure,shared⟩,fun all => different (all _ _ _ shared.1 shared.2.1 shared.2.2)⟩

/-- ST I. 78.3, arg. 3 Two contrarieties within touch. -/
theorem the_hot_and_cold_and_the_wet_and_dry_require_distinct_tactile_faculties_if_each_specific_faculty_has_one_contrariety
    (Person Kind : Type)
    (thermal moisture : Person)
    (temperature wetness : Kind)
    (range : Person → Kind)
    (first : range thermal = temperature)
    (second : range moisture = wetness)
    (different : temperature ≠ wetness)
    : thermal ≠ moisture ∧ range thermal ≠ range moisture := by
  have h : range thermal ≠ range moisture := fun e => different (first.symm.trans (e.trans second))
  exact ⟨fun e => h (congrArg range e),h⟩

/-- ST I. 78.3, arg. 4 Taste as a kind of touch. -/
theorem taking_taste_as_a_species_of_touch_excludes_their_being_coordinate_only_if_coordinate_kinds_never_contain_one_another
    (Person Kind : Type)
    (tongue : Person)
    (taste touch : Kind)
    (acts : Person → Kind → Prop)
    (coordinate : Kind → Kind → Prop)
    (sample : acts tongue taste)
    (included : ∀ p, acts p taste → acts p touch)
    (separate : ∀ x y, coordinate x y → ¬ (∃ p, acts p x ∧ acts p y))
    : (acts tongue taste ∧ acts tongue touch) ∧ ¬ coordinate taste touch := by
  have h := included _ sample
  exact ⟨⟨sample,h⟩,fun c => separate _ _ c ⟨tongue,sample,h⟩⟩

/-- ST I. 78.3, s. c. The scope of Aristotle’s five senses. -/
theorem aristotles_no_sixth_sense_excludes_an_extra_modality_only_given_exhaustion_by_contact_and_the_distance_media
    (Kind : Type)
    (contact distant included : Kind → Prop)
    (division : ∀ s, contact s ∨ distant s)
    (near : ∀ s, contact s → included s)
    (far : ∀ s, distant s → included s)
    : (∀ s, included s) ∧ ¬ (∃ s, ¬ included s) := by
  have h : ∀ s, included s := fun s => (division s).elim (near s) (far s)
  exact ⟨h,fun ⟨s,k⟩ => k (h s)⟩

/-- ST I. 78.3, co. What explains the choice of organs and media. -/
theorem a_common_medium_for_sound_and_color_is_compatible_with_distinct_proper_stimuli_and_distinct_powers
    (Person Kind : Type)
    (sight hearing : Person)
    (color sound air : Kind)
    (obj medium : Person → Kind)
    (available : Kind → Prop)
    (visual : obj sight = color)
    (auditory : obj hearing = sound)
    (different : color ≠ sound)
    (stimuli : available color ∧ available sound)
    (shared : medium sight = air ∧ medium hearing = air)
    : (sight ≠ hearing ∧ medium sight = medium hearing) ∧ ¬ (∀ x y, medium x = medium y → x = y) := by
  have d := the_passive_senses_of_color_and_sound_differ_by_the_proper_character_of_the_stimulus Person Kind sight hearing color sound obj available visual auditory different stimuli
  have m := shared.1.trans shared.2.symm
  exact ⟨⟨d.1.1,m⟩,fun all => d.1.1 (all _ _ m)⟩

/-- ST I. 78.3, co. Receiving a sensible form and becoming qualified. -/
theorem the_unchanged_color_of_the_seeing_eye_and_the_warmed_insentient_stone_separate_two_directions_of_implication
    (Kind : Type)
    (eye stone : Kind)
    (physically senses intentionally : Kind → Prop)
    (sees : senses eye ∧ ¬ physically eye)
    (heat : physically stone)
    (lifeless : ¬ intentionally stone)
    (requiresForm : ∀ x, senses x → intentionally x)
    : (¬ (∀ x, physically x → senses x) ∧ ¬ (∀ x, senses x → physically x)) ∧ eye ≠ stone := by
  have s := incidental_heating_does_not_amount_to_sensing_heat Kind stone physically intentionally senses heat lifeless requiresForm
  exact ⟨⟨fun all => s.2 (all _ s.1),fun all => sees.2 (all _ sees.1)⟩,fun e => sees.2 (e ▸ heat)⟩

/-- ST I. 78.3, co. Sound, odor and the site of change. -/
theorem percussion_and_alteration_supply_different_changes_on_the_side_of_an_object_though_both_leave_the_organ_unchanged_in_the_relevant_respect
    (Kind : Type)
    (sight sound smell : Kind)
    (sourceChanges organChanges localMotion : Kind → Prop)
    (visual : ¬ sourceChanges sight ∧ ¬ organChanges sight)
    (acoustic : sourceChanges sound ∧ localMotion sound ∧ ¬ organChanges sound)
    (odor : sourceChanges smell ∧ ¬ localMotion smell ∧ ¬ organChanges smell)
    : (sight ≠ sound ∧ sight ≠ smell ∧ sound ≠ smell) ∧ ¬ (∀ x, sourceChanges x → organChanges x) := by
  exact ⟨⟨fun e => visual.1 (e ▸ acoustic.1),fun e => visual.1 (e ▸ odor.1),fun e => odor.2.1 (e ▸ acoustic.2.1)⟩,fun all => acoustic.2.2 (all _ acoustic.1)⟩

/-- ST I. 78.3, ad 1 Alterative qualities and proper stimuli. -/
theorem a_quality_capable_of_altering_an_inanimate_body_can_be_a_sensible_stimulus_without_making_every_accident_a_proper_stimulus
    (Kind : Type)
    (heat relation : Kind)
    (accident alterative proper : Kind → Prop)
    (cases : accident heat ∧ alterative heat ∧ accident relation ∧ ¬ alterative relation)
    (criterion : ∀ x, proper x ↔ alterative x)
    : (proper heat ∧ ¬ proper relation) ∧ ¬ (∀ x, accident x → proper x) := by
  have h := (criterion heat).2 cases.2.1
  have k : ¬ proper relation := fun v => cases.2.2.2 ((criterion relation).1 v)
  exact ⟨⟨h,k⟩,fun all => k (all _ cases.2.2.1)⟩

/-- ST I. 78.3, ad 2 How a common sensible affects perception. -/
theorem white_surfaces_of_different_extent_can_modify_one_visual_impression_without_supplying_two_proper_senses
    (Person Kind : Type)
    (small large : Person)
    (color : Person → Kind)
    (extent impression : Person → Nat)
    (same : color small = color large)
    (size : extent small < extent large)
    (modulation : ∀ x y, color x = color y → extent x < extent y → impression x < impression y)
    : (color small = color large ∧ impression small < impression large) ∧ ¬ (∀ x y, color x = color y → impression x = impression y) := by
  have h := modulation _ _ same size
  exact ⟨⟨same,h⟩,fun all => (Nat.ne_of_lt h) (all _ _ same)⟩

/-- ST I. 78.3, ad 3 A generic unity of touch. -/
theorem coextensive_tactile_reception_through_the_body_can_hide_a_distinction_that_the_tongues_restricted_range_reveals
    (Person Kind : Type)
    (heat moisture taste : Person)
    (tongue hand : Kind)
    (atSite : Person → Kind → Prop)
    (together : ∀ p, atSite heat p ↔ atSite moisture p)
    (bodily : atSite heat hand ∧ atSite heat tongue)
    (flavor : atSite taste tongue ∧ ¬ atSite taste hand)
    : (atSite moisture hand ∧ atSite moisture tongue ∧ atSite taste tongue) ∧ (taste ≠ heat ∧ taste ≠ moisture) := by
  have h := (together hand).1 bodily.1
  exact ⟨⟨h,(together tongue).1 bodily.2,flavor.1⟩,⟨fun e => flavor.2 (e ▸ bodily.1),fun e => flavor.2 (e ▸ h)⟩⟩

/-- ST I. 78.3, ad 3 The alternative of a common tactile object. -/
theorem distinct_pairs_of_tactile_contraries_can_share_a_single_unnamed_generic_object
    (Kind : Type)
    (temperature moisture tactile : Kind)
    (under : Kind → Kind → Prop)
    (named : Kind → Prop)
    (pairs : temperature ≠ moisture)
    (includes : under temperature tactile ∧ under moisture tactile)
    (noName : ¬ named tactile)
    : (∃ g, under temperature g ∧ under moisture g ∧ ¬ named g) ∧ ¬ (∀ x y g, under x g → under y g → x = y) := by
  exact ⟨⟨tactile,includes.1,includes.2,noName⟩,fun all => pairs (all _ _ _ includes.1 includes.2)⟩

/-- ST I. 78.3, ad 4 The restricted tactile species. -/
theorem a_tongue_only_species_can_belong_to_touch_generically_and_differ_from_the_tactile_operations_found_in_the_hand
    (Kind : Type)
    (tongue hand : Kind)
    (tastes bodilyTouch genericTouch : Kind → Prop)
    (tongueCase : tastes tongue ∧ bodilyTouch tongue)
    (handCase : bodilyTouch hand ∧ ¬ tastes hand)
    (genus : ∀ p, tastes p ∨ bodilyTouch p → genericTouch p)
    : (genericTouch tongue ∧ genericTouch hand) ∧ ¬ (∀ p, genericTouch p → tastes p) ∧ ¬ (∀ p, bodilyTouch p → tastes p) := by
  have h := genus _ (Or.inr handCase.1)
  exact ⟨⟨genus _ (Or.inl tongueCase.1),h⟩,fun all => handCase.2 (all _ h),fun all => handCase.2 (all _ handCase.1)⟩

/-- ST I. 78.3, ad 4 The preparatory quality and the proper quality. -/
theorem tasting_sweetness_can_require_moisture_without_requiring_the_tongue_to_become_sweet
    (Kind : Type)
    (tasting touching : Kind)
    (organChanges properQuality preparatory : Kind → Prop)
    (flavor : organChanges tasting ∧ preparatory tasting ∧ ¬ properQuality tasting)
    (contact : organChanges touching ∧ properQuality touching)
    : (tasting ≠ touching ∧ preparatory tasting) ∧ ¬ (∀ e, organChanges e → properQuality e) := by
  exact ⟨⟨fun e => flavor.2.2 (e ▸ contact.2),flavor.2.1⟩,fun all => flavor.2.2 (all _ flavor.1)⟩

end Aquinas.Prima
