import Scholasticism.Aquinas.FiveExternalSensesAndTheReceptionOfSensibleForm

namespace Aquinas.Prima

/-- ST I. 78.4, arg. 1 Two meanings of common. -/
theorem a_generic_common_sense_would_include_sight_among_its_instances_and_could_not_be_coordinate_with_sight
    (Kind : Type)
    (vision : Kind)
    (visual generic : Kind → Prop)
    (caseSight : visual vision)
    (predication : ∀ x, visual x → generic x)
    : (∃ x, visual x ∧ generic x) ∧ ¬ (∀ x, visual x → ¬ generic x) := by
  exact ⟨⟨vision,caseSight,predication _ caseSight⟩,fun all => all _ caseSight (predication _ caseSight)⟩

/-- ST I. 78.4, arg. 2 The proper sensible and the act of seeing. -/
theorem the_nearness_of_seeing_to_sight_would_make_seeing_visible_only_with_a_monotonic_rule_for_access_to_objects
    (Kind : Type)
    (color seeing : Kind)
    (distance : Kind → Nat)
    (visible : Kind → Prop)
    (stimulus : visible color)
    (nearer : distance seeing < distance color)
    (monotone : ∀ x y, distance x < distance y → visible y → visible x)
    : visible seeing ∧ seeing ≠ color := by
  exact ⟨monotone _ _ nearer stimulus,fun e => Nat.lt_irrefl _ (e ▸ nearer)⟩

/-- ST I. 78.4, arg. 3 Affections of primary sensation. -/
theorem assigning_memory_and_imagination_to_primary_sensation_excludes_further_powers_only_if_every_dependent_operation_is_identical_with_its_source
    (Kind : Type)
    (primarySense image memory : Kind)
    (depends : Kind → Kind → Prop)
    (affections : depends image primarySense ∧ depends memory primarySense)
    (identity : ∀ x y, depends x y → x = y)
    : image = memory ∧ image = primarySense := by
  have h := identity _ _ affections.1
  have k := identity _ _ affections.2
  exact ⟨h.trans k.symm,h⟩

/-- ST I. 78.4, arg. 4 A missing sense and its science. -/
theorem losing_a_sense_can_remove_a_route_to_knowledge_without_showing_that_every_item_known_is_an_object_of_that_sense
    (Kind : Type)
    (percept significance : Kind)
    (sensible learned : Kind → Prop)
    (drawsOn : Kind → Kind → Prop)
    (entry : sensible percept)
    (result : learned significance ∧ ¬ sensible significance)
    (dependence : drawsOn significance percept)
    : (∃ x y, learned x ∧ drawsOn x y ∧ sensible y ∧ ¬ sensible x) ∧ ¬ (∀ x, learned x → sensible x) := by
  exact ⟨⟨significance,percept,result.1,dependence,entry,result.2⟩,fun all => result.2 (all _ result.1)⟩

/-- ST I. 78.4, arg. 5 Comparing two distances between acts. -/
theorem the_objection_splits_human_cogitation_from_estimation_if_every_equal_or_greater_difference_of_operation_splits_its_power
    (Kind : Type)
    (estimation imagination comparison memory recollection : Kind)
    (distance : Kind → Kind → Nat)
    (power : Kind → Kind)
    (reference : power estimation ≠ power imagination)
    (greater : distance estimation imagination ≤ distance comparison estimation ∧ distance estimation imagination ≤ distance recollection memory)
    (transfer : ∀ x y, power estimation ≠ power imagination → distance estimation imagination ≤ distance x y → power x ≠ power y)
    : power comparison ≠ power estimation ∧ power recollection ≠ power memory := by
  exact ⟨transfer _ _ reference greater.1,transfer _ _ reference greater.2⟩

/-- ST I. 78.4, arg. 6 Three visions in Augustine. -/
theorem the_three_modes_of_vision_would_exclude_further_interior_powers_only_if_one_mode_always_meant_one_power
    (Person Kind : Type)
    (recall picture : Person)
    (mode : Person → Kind)
    (source : Person → Kind)
    (sameClass : mode recall = mode picture)
    (separate : source recall ≠ source picture)
    : (∃ x y, mode x = mode y ∧ source x ≠ source y) ∧ ¬ (∀ x y, mode x = mode y → source x = source y) := by
  exact ⟨⟨recall,picture,sameClass,separate⟩,fun all => separate (all _ _ sameClass)⟩

/-- ST I. 78.4, s. c. Avicenna’s fifth operation. -/
theorem avicenna_distinguishes_reception_and_retention_from_composition_even_when_the_material_for_a_new_image_was_already_stored
    (Kind : Type)
    (first second composite : Kind)
    (retained produced : Kind → Prop)
    (joins : Kind → Kind → Kind)
    (parts : retained first ∧ retained second)
    (composition : joins first second = composite ∧ produced composite)
    (newImage : ¬ retained composite)
    : (composite ≠ first ∧ composite ≠ second ∧ produced (joins first second)) ∧ ¬ (∀ x y, retained x → retained y → retained (joins x y)) := by
  exact ⟨⟨fun e => newImage (e ▸ parts.1),fun e => newImage (e ▸ parts.2),composition.1 ▸ composition.2⟩,fun all => newImage (composition.1 ▸ all _ _ parts.1 parts.2)⟩

/-- ST I. 78.4, co. Seeking a thing in its absence. -/
theorem an_animal_searching_for_absent_food_requires_a_retained_representation_that_current_contact_does_not_supply
    (Person Kind : Type)
    (animal : Person)
    (food : Kind)
    (pursues present represented retains : Person → Kind → Prop)
    (search : pursues animal food)
    (absence : ¬ present animal food)
    (guidance : ∀ x y, pursues x y → represented x y)
    (image : ∀ x y, represented x y → ¬ present x y → retains x y)
    : (represented animal food ∧ retains animal food) ∧ ¬ (∀ x y, pursues x y → present x y) := by
  have h := pursuing_an_absent_object_requires_more_than_current_sensation Person Kind animal food pursues present represented retains search absence guidance image
  exact ⟨⟨guidance _ _ search,h⟩,fun all => absence (all _ _ search)⟩

/-- ST I. 78.4, co. Taking and keeping an impression. -/
theorem easy_reception_and_durable_retention_can_vary_in_opposite_directions_in_different_substrates
    (Kind : Type)
    (damp dry : Kind)
    (ease duration : Kind → Nat)
    (reception : ease dry < ease damp)
    (preservation : duration damp < duration dry)
    : (damp ≠ dry ∧ ¬ (∀ x y, ease x < ease y → duration x ≤ duration y)) ∧ ¬ (∀ x y, duration x < duration y → ease x ≤ ease y) := by
  exact ⟨⟨fun e => Nat.lt_irrefl _ (e ▸ reception),fun all => (Nat.not_le_of_lt preservation) (all _ _ reception)⟩,fun all => (Nat.not_le_of_lt reception) (all _ _ preservation)⟩

/-- ST I. 78.4, co. Avoiding an enemy and gathering useful material. -/
theorem the_sheep_fleeing_a_wolf_and_the_bird_collecting_straw_require_different_practical_significances_beyond_sensory_pleasantness
    (Kind : Type)
    (wolf straw : Kind)
    (avoids pursues disagreeable pleasant harmful useful : Kind → Prop)
    (sheep : avoids wolf ∧ harmful wolf ∧ ¬ disagreeable wolf)
    (bird : pursues straw ∧ useful straw ∧ ¬ pleasant straw)
    : (harmful wolf ∧ useful straw) ∧ ¬ (∀ x, avoids x → disagreeable x) ∧ ¬ (∀ x, pursues x → pleasant x) := by
  exact ⟨⟨sheep.2.1,bird.2.1⟩,fun all => sheep.2.2 (all _ sheep.1),fun all => bird.2.2 (all _ bird.1)⟩

/-- ST I. 78.4, co. Two distinctions yielding four internal offices. -/
theorem the_four_internal_offices_are_distinguished_by_what_is_apprehended_and_by_whether_it_is_received_or_kept
    (Person : Type)
    (common image estimation memory : Person)
    (form kept : Person → Prop)
    (receivesForm : form common ∧ ¬ kept common)
    (storesForm : form image ∧ kept image)
    (receivesMeaning : ¬ form estimation ∧ ¬ kept estimation)
    (storesMeaning : ¬ form memory ∧ kept memory)
    : (common ≠ image ∧ common ≠ estimation ∧ common ≠ memory) ∧ (image ≠ estimation ∧ image ≠ memory ∧ estimation ≠ memory) := by
  exact ⟨⟨fun e => receivesForm.2 (e ▸ storesForm.2),fun e => receivesMeaning.1 (e ▸ receivesForm.1),fun e => storesMeaning.1 (e ▸ receivesForm.1)⟩,⟨fun e => receivesMeaning.1 (e ▸ storesForm.1),fun e => storesMeaning.1 (e ▸ storesForm.1),fun e => receivesMeaning.2 (e ▸ storesMeaning.2)⟩⟩

/-- ST I. 78.4, co. The image of a golden mountain. -/
theorem the_gold_and_the_mountain_can_be_recombined_in_imagination_without_any_prior_sighting_of_a_golden_mountain
    (Kind : Type)
    (gold mountain composite : Kind)
    (saw pictured : Kind → Prop)
    (joins : Kind → Kind → Kind)
    (parts : saw gold ∧ saw mountain)
    (stored : ∀ x, saw x → pictured x)
    (compose : ∀ x y, pictured x → pictured y → pictured (joins x y))
    (identity : joins gold mountain = composite)
    (novel : ¬ saw composite)
    : (pictured composite ∧ ¬ saw composite) ∧ ¬ (∀ x, pictured x → saw x) := by
  have h : pictured composite := identity ▸ compose _ _ (stored _ parts.1) (stored _ parts.2)
  exact ⟨⟨h,novel⟩,fun all => novel (all _ h)⟩

/-- ST I. 78.4, co. Remembering and recollecting. -/
theorem spontaneous_recall_and_an_ordered_search_that_recovers_an_event_supply_different_ways_to_a_particular_past_object
    (Kind : Type)
    (beginning clue event : Kind)
    (recalls : Kind → Prop)
    (leadsTo : Kind → Kind → Prop)
    (start : recalls beginning)
    (route : leadsTo beginning clue ∧ leadsTo clue event)
    (following : ∀ x y, recalls x → leadsTo x y → recalls y)
    : recalls clue ∧ recalls event ∧ (∃ x, leadsTo beginning x ∧ leadsTo x event) := by
  have h := following _ _ start route.1
  exact ⟨h,following _ _ h route.2,⟨clue,route⟩⟩

/-- ST I. 78.4, ad 1 A common root of two faculties. -/
theorem one_root_of_sight_and_hearing_can_be_distinct_from_both_powers_that_depend_on_it
    (Kind : Type)
    (root sight hearing : Kind)
    (depends : Kind → Kind → Prop)
    (converge : depends sight root ∧ depends hearing root)
    (strict : ∀ x, ¬ depends x x)
    : (root ≠ sight ∧ root ≠ hearing) ∧ (∃ r, depends sight r ∧ depends hearing r) := by
  exact ⟨⟨fun e => strict _ (e ▸ converge.1),fun e => strict _ (e ▸ converge.2)⟩,⟨root,converge⟩⟩

/-- ST I. 78.4, ad 2 Judging across the senses. -/
theorem neither_sight_nor_taste_can_compare_white_with_sweet_when_comparison_requires_both_objects
    (Person Kind : Type)
    (sight taste common : Person)
    (white sweet : Kind)
    (gets : Person → Kind → Prop)
    (compares : Person → Kind → Kind → Prop)
    (proper : ¬ gets sight sweet ∧ ¬ gets taste white)
    (both : gets common white ∧ gets common sweet)
    (requirement : ∀ s x y, compares s x y → gets s x ∧ gets s y)
    : (¬ compares sight white sweet ∧ ¬ compares taste white sweet) ∧ (gets common white ∧ gets common sweet) := by
  exact ⟨⟨fun h => proper.1 (requirement _ _ _ h).2,fun h => proper.2 (requirement _ _ _ h).1⟩,both⟩

/-- ST I. 78.4, ad 2 Seeing and noticing that one sees. -/
theorem perceiving_the_act_of_seeing_requires_reception_beyond_sights_proper_object_on_aquinass_account
    (Person Kind : Type)
    (sight common : Person)
    (color seeing : Kind)
    (receives : Person → Kind → Prop)
    (visual : receives sight color)
    (limit : ¬ receives sight seeing)
    (follow : receives sight color → receives common seeing)
    : (receives common seeing ∧ common ≠ sight) ∧ ¬ (∀ x, receives common x → receives sight x) := by
  have h := follow visual
  exact ⟨⟨h,fun e => limit (e ▸ h)⟩,fun all => limit (all _ h)⟩

/-- ST I. 78.4, ad 3 Dependence through another power. -/
theorem being_an_affection_of_the_primary_sensitive_principle_is_compatible_with_a_distinct_proximate_power_of_the_same_soul
    (Kind : Type)
    (soul primarySense image : Kind)
    (bearer : Kind → Kind)
    (mediates : Kind → Kind → Prop)
    (root : bearer primarySense = soul)
    (secondary : bearer image = soul)
    (middle : mediates primarySense image)
    (subjectDiffers : soul ≠ primarySense)
    (strict : ∀ x, ¬ mediates x x)
    : (bearer primarySense = bearer image ∧ mediates primarySense image) ∧ primarySense ≠ image := by
  have h := surface_and_color_can_have_one_substantial_subject_while_the_surface_mediates_the_reception_of_color Kind soul primarySense image bearer mediates root secondary middle subjectDiffers
  exact ⟨⟨h.1.1.symm,h.1.2⟩,fun e => strict _ (e ▸ middle)⟩

/-- ST I. 78.4, ad 4 Sensory origin and the content later apprehended. -/
theorem beginning_from_sense_in_encountering_a_wolf_need_not_make_harmfulness_a_proper_stimulus_of_an_external_sense
    (Kind : Type)
    (shape danger : Kind)
    (visible estimated : Kind → Prop)
    (promptedBy : Kind → Kind → Prop)
    (encounter : visible shape)
    (significance : estimated danger ∧ ¬ visible danger)
    (prompt : promptedBy danger shape)
    : (shape ≠ danger ∧ promptedBy danger shape ∧ estimated danger) ∧ ¬ (∀ x y, promptedBy x y → visible y → visible x) := by
  exact ⟨⟨fun e => significance.2 (e ▸ encounter),prompt,significance.1⟩,fun all => significance.2 (all _ _ prompt encounter)⟩

/-- ST I. 78.4, ad 5 Particular reason and the animal estimate. -/
theorem sharing_a_type_of_particular_apprehension_is_compatible_with_distinct_modes_in_instinct_and_rationally_assisted_comparison
    (Person Kind : Type)
    (estimate comparison : Person)
    (faculty : Person → Kind)
    (reflective : Person → Prop)
    (same : faculty estimate = faculty comparison)
    (animal : ¬ reflective estimate)
    (human : reflective comparison)
    : (estimate ≠ comparison ∧ faculty estimate = faculty comparison) ∧ ¬ (∀ x y, faculty x = faculty y → (reflective x ↔ reflective y)) := by
  exact ⟨⟨fun e => animal (e ▸ human),same⟩,fun all => animal ((all _ _ same).2 human)⟩

/-- ST I. 78.4, ad 6 Augustine’s spiritual vision. -/
theorem the_shared_class_of_apprehending_bodily_likenesses_does_not_turn_all_such_acts_into_one_proximate_operation
    (Kind : Type)
    (letters neighbor love stored compared : Kind)
    (presentToEye pictured understood : Kind → Prop)
    (operation : Kind → Nat)
    (reading : presentToEye letters)
    (imagined : ¬ presentToEye neighbor ∧ pictured neighbor)
    (charity : understood love ∧ ¬ pictured love)
    (middle : pictured stored ∧ pictured compared)
    (difference : operation stored ≠ operation compared)
    : (neighbor ≠ love ∧ (∃ x, pictured x ∧ ¬ presentToEye x)) ∧ ¬ (∀ x y, pictured x → pictured y → operation x = operation y) := by
  have h := an_absent_neighbour_imagined_and_the_love_grasped_in_a_command_exhibit_two_kinds_of_object_beyond_present_visual_stimuli Kind letters neighbor love presentToEye pictured understood reading imagined charity
  exact ⟨⟨h.1.2,h.2.2⟩,fun all => difference (all _ _ middle.1 middle.2)⟩

end Aquinas.Prima
