import Scholasticism.Aquinas.OneInteriorWordAndTheManyThingsItExpresses

namespace Aquinas.Prima

/-- ST I. 35.1, arg. 1 One image to which humanity is made. -/
theorem the_single_exemplar_of_the_three_divine_persons_is_common_under_the_reading_taken_from_fulgentius
    (Person Kind : Type)
    (speaker partner : Person)
    (nature : Person → Kind)
    (invites sharesImage : Person → Person → Prop)
    (plural : invites speaker partner)
    (persons : ∀ p q, invites p q → p ≠ q)
    (possessive : sharesImage speaker partner)
    (unity : ∀ p q, sharesImage p q → nature p = nature q)
    : (speaker ≠ partner ∧ nature speaker = nature partner) ∧ ¬ (∀ p q, invites p q → nature p ≠ nature q) := by
  have h := Lombard.the_plural_utterance_and_the_shared_image_exclude_both_a_solitary_speaker_and_an_alien_partner speaker partner nature invites sharesImage plural persons possessive unity
  exact ⟨h.1,h.2.2⟩

/-- ST I. 35.1, arg. 2 Hilary’s definition of image. -/
theorem treating_hilarys_species_as_an_unqualified_essential_form_would_distribute_image_to_the_original
    (Person Kind : Type)
    (son father : Person)
    (nature : Person → Kind)
    (named : Person → Prop)
    (form : Kind → Prop)
    (image : named son)
    (common : nature son = nature father)
    (essential : ∀ p, named p ↔ form (nature p))
    : named father ∧ (∀ x y, nature x = nature y → named x → named y) := by
  have general : ∀ x y, nature x = nature y → named x → named y := fun x y eq h => (essential y).mpr (eq ▸ (essential x).mp h)
  exact ⟨general _ _ common image,general⟩

/-- ST I. 35.1, arg. 3 Does imitation imply succession. -/
theorem requiring_every_act_of_imitation_to_be_temporally_later_would_exclude_a_coeternal_image
    (Kind : Type)
    (son father : Kind)
    (image later : Kind → Kind → Prop)
    (requirement : ∀ x y, image x y → later x y)
    (coeternal : ¬ later son father)
    : ¬ image son father := fun h => coeternal (requirement _ _ h)

/-- ST I. 35.1, s. c. Augustine on an image in relation to itself. -/
theorem augustines_challenge_to_self_reference_distinguishes_the_images_bearer_from_its_original_without_dividing_nature
    (Person Kind : Type)
    (son father : Person)
    (image : Person → Person → Prop)
    (nature : Person → Kind)
    (relative : Person → Prop)
    (witness : image son father)
    (noSelf : ∀ p, ¬ image p p)
    (perfect : ∀ x y, image x y → nature x = nature y)
    (denomination : ∀ x y, image x y → relative x)
    : relative son ∧ son ≠ father ∧ nature son = nature father := ⟨denomination _ _ witness,Lombard.being_someones_image_presupposes_a_distinction_from_the_original_it_manifests son father image nature witness noSelf perfect⟩

/-- ST I. 35.1, co. A wall the color of an animal. -/
theorem color_copied_onto_a_wall_fails_the_specific_likeness_required_for_a_portrait
    (Kind : Type)
    (patch drawing animal : Kind)
    (color specific figure fromModel image : Kind → Kind → Prop)
    (patchData : color patch animal ∧ fromModel patch animal ∧ ¬ specific patch animal ∧ ¬ figure patch animal)
    (drawingData : figure drawing animal ∧ fromModel drawing animal)
    (criterion : ∀ x y, image x y ↔ fromModel x y ∧ (specific x y ∨ figure x y))
    : (¬ image patch animal ∧ image drawing animal) ∧ ¬ (∀ x y, color x y → fromModel x y → image x y) := by
  have n : ¬ image patch animal := fun i => (((criterion _ _).mp i).2).elim patchData.2.2.1 patchData.2.2.2
  exact ⟨⟨n,(criterion _ _).mpr ⟨drawingData.2,Or.inr drawingData.1⟩⟩,fun all => n (all _ _ patchData.1 patchData.2.1)⟩

/-- ST I. 35.1, co. Two equal eggs and an image in a mirror. -/
theorem augustines_equal_eggs_are_a_counterexample_to_inferring_image_from_equality_and_resemblance
    (Kind : Type)
    (first second reflection person : Kind)
    (resembles derived image equal : Kind → Kind → Prop)
    (eggs : resembles first second ∧ equal first second ∧ ¬ derived first second)
    (mirror : image reflection person ∧ ¬ equal reflection person)
    (analysis : ∀ x y, image x y ↔ resembles x y ∧ derived x y)
    : ¬ (∀ x y, equal x y → resembles x y → image x y) ∧ ¬ (∀ x y, image x y → equal x y) := by
  have n := an_image_requires_likeness_with_origin Kind image resembles derived analysis first second eggs.1 eggs.2.2
  exact ⟨fun all => n (all _ _ eggs.2.1 eggs.1),fun all => mirror.2 (all _ _ mirror.1)⟩

/-- ST I. 35.1, co. Why image is a personal name. -/
theorem a_divine_image_with_its_specific_likeness_received_from_another_marks_a_personal_origin
    (Person : Type)
    (son father : Person)
    (derived similar image : Person → Person → Prop)
    (personal : Person → Prop)
    (origin : derived son father)
    (likeness : similar son father)
    (account : ∀ x y, image x y ↔ derived x y ∧ similar x y)
    (classification : ∀ x y, derived x y → personal x)
    (noSelf : ∀ x, ¬ derived x x)
    : (image son father ∧ personal son) ∧ son ≠ father := ⟨⟨(account _ _).mpr ⟨origin,likeness⟩,classification _ _ origin⟩,fun e => noSelf _ (e ▸ origin)⟩

/-- ST I. 35.1, ad 1 An exemplar called an image. -/
theorem reversing_the_relation_from_exemplar_to_image_changes_the_subject_that_derives_from_another
    (Person : Type)
    (human god : Person)
    (imageOf exemplarOf : Person → Person → Prop)
    (creation : imageOf human god)
    (converse : ∀ x y, exemplarOf x y ↔ imageOf y x)
    (origin : ∀ x y, imageOf x y → ¬ imageOf y x)
    : (exemplarOf god human ∧ ¬ imageOf god human) ∧ ¬ (∀ x y, exemplarOf x y → imageOf x y) := by
  have ex := (converse god human).mpr creation
  have n := origin _ _ creation
  exact ⟨⟨ex,n⟩,fun all => n (all _ _ ex)⟩

/-- ST I. 35.1, ad 2 A form derived from another. -/
theorem the_same_form_received_in_one_direction_can_ground_a_relative_name_without_a_second_species
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (equal received : Person → Person → Prop)
    (shared : nature father = nature son)
    (equality : ∀ p q, nature p = nature q → equal p q)
    (expression : received son father)
    (underived : ¬ received father son)
    : (equal son father ∧ equal father son) ∧ ¬ (∀ p q, equal p q → received p q) := by
  have h := Lombard.the_images_received_equality_is_reciprocal_in_perfection_and_asymmetric_in_its_origin father son nature equal received shared equality expression underived
  exact ⟨h.1,fun all => h.2.2 (all _ _ h.1.2)⟩

/-- ST I. 35.1, ad 3 Assimilation without a temporal interval. -/
theorem a_coeternal_likeness_received_from_another_suffices_to_refute_temporal_posteriority_as_a_condition_of_imitation
    (Person : Type)
    (son father : Person)
    (fromSource like later : Person → Person → Prop)
    (origin : fromSource son father)
    (likeness : like son father)
    (timeless : ¬ later son father)
    : (fromSource son father ∧ like son father) ∧ ¬ (∀ p q, fromSource p q → like p q → later p q) := ⟨⟨origin,likeness⟩,fun all => timeless (all _ _ origin likeness)⟩

/-- ST I. 35.1, s. c. An essential predicate and a personal title. -/
theorem the_image_title_and_the_word_title_follow_the_same_relational_rule_in_lombards_reception_of_augustine
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (imageOf : Person → Person → Prop)
    (origin : imageOf son father)
    (relative : ∀ x, ¬ imageOf x x)
    (divinity : nature son = nature father)
    : son ≠ father ∧ ¬ (∀ p q, nature p = nature q → imageOf p father → imageOf q father) := by
  have h := Lombard.the_personal_term_word_is_not_distributed_with_the_essence father son (fun p => imageOf p father) nature origin (relative father) divinity
  exact ⟨fun e => relative father (e ▸ origin),h⟩

/-- ST I. 35.1, s. c. The original of an image. -/
theorem augustines_sole_image_and_the_fathers_being_imaged_do_not_imply_a_second_personal_image
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (imageOf : Person → Person → Prop)
    (witness : imageOf son father)
    (roles : ∀ i p, imageOf i p → i = son ∧ p = father)
    (distinct : father ≠ son)
    (shared : nature son = nature father)
    : (∃ x, imageOf x father) ∧ ¬ (∃ original, imageOf father original) ∧ ¬ (∀ p, (∃ i, imageOf i p) → (∃ original, imageOf p original)) := by
  have h := Lombard.the_fathers_being_the_original_of_the_image_does_not_make_him_a_second_image father son nature imageOf witness roles distinct shared
  have original : ∃ x, imageOf x father := ⟨son,h.1.1⟩
  exact ⟨original,h.1.2,fun all => h.1.2 (all father original)⟩

/-- ST I. 35.1, arg. 1 Why one image bears on three natures. -/
theorem the_one_exemplar_for_all_three_persons_excludes_unequal_natures_under_fulgentiuss_explicit_condition
    (Person Kind : Type)
    (father son spirit : Person)
    (model : Kind)
    (nature exemplar : Person → Kind)
    (unequal : Kind → Kind → Prop)
    (three : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    (one : exemplar father = model ∧ exemplar son = model ∧ exemplar spirit = model)
    (premise : ∀ p q, unequal (nature p) (nature q) → exemplar p ≠ exemplar q)
    : (¬ unequal (nature father) (nature son) ∧ ¬ unequal (nature father) (nature spirit) ∧ ¬ unequal (nature son) (nature spirit)) ∧ father ≠ spirit := by
  have h := Lombard.fulgentiuss_singular_image_excludes_unequal_divine_natures_with_the_added_premise_about_their_exemplars father son spirit model nature exemplar unequal three one premise
  exact ⟨h.2,h.1.2.1⟩

/-- ST I. 35.1, ad 1 Why the Father can supply the exemplar without being an image of another. -/
theorem belonging_to_the_common_model_for_human_creation_and_being_the_personal_image_have_different_extensions
    (Person Kind : Type)
    (father son : Person)
    (model : Kind)
    (nature : Person → Kind)
    (imageOf : Person → Person → Prop)
    (sonImage : imageOf son father)
    (roles : ∀ i p, imageOf i p → i = son ∧ p = father)
    (distinct : father ≠ son)
    (source : nature father = model)
    (received : nature son = model)
    : (nature father = model ∧ ¬ (∃ p, imageOf father p)) ∧ ¬ (∀ p, nature p = model → (∃ orig, imageOf p orig)) := by
  have h := Lombard.the_common_model_of_human_creation_can_belong_to_the_father_and_the_son_while_only_the_son_is_the_personal_image father son model nature imageOf sonImage roles distinct source received
  exact ⟨⟨h.1.1,h.2.1.2⟩,h.2.2⟩

end Aquinas.Prima
