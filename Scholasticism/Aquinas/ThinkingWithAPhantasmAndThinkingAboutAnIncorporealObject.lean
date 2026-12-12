import Scholasticism.Aquinas.SensationImageryAndTheGroundsOfAnIntellectualJudgment

namespace Aquinas.Prima

/-- ST I. 84.7, arg. 1 Two senses of an intellect in act. -/
theorem a_form_retained_while_attention_is_elsewhere_supplies_one_actuality_without_the_present_exercise_of_that_understanding
    (Kind : Type)
    (music geometry : Kind)
    (retains cherishes considers : Kind → Prop)
    (training : retains music ∧ cherishes music)
    (exercise : considers geometry ∧ ¬ considers music)
    : (retains music ∧ ¬ considers music) ∧ ¬ (∀ x, retains x → considers x) ∧ music ≠ geometry := by
  have h := habitual_knowledge_can_remain_when_attention_moves_from_music_to_geometry Kind music geometry retains cherishes considers training exercise
  exact ⟨⟨h.1.2.1,exercise.2⟩,h.2,h.1.1⟩

/-- ST I. 84.7, arg. 2 Two different absences. -/
theorem imagining_an_absent_object_removes_the_need_for_present_sensation_while_leaving_a_particular_image_available
    (Stage : Type)
    (recall : Stage)
    (objectPresent hasParticularImage imagines : Stage → Prop)
    (absence : ¬ objectPresent recall)
    (actualImage : hasParticularImage recall)
    (operation : ∀ t, hasParticularImage t → imagines t)
    : (imagines recall ∧ hasParticularImage recall ∧ ¬ objectPresent recall) ∧ ¬ (∀ t, imagines t → objectPresent t) := by
  have h := operation _ actualImage
  exact ⟨⟨h,actualImage,absence⟩,fun all => absence (all _ h)⟩

/-- ST I. 84.7, arg. 3 The proposed counterexample from incorporeal things. -/
theorem cognition_of_truth_without_an_image_of_truth_refutes_a_requirement_of_direct_depiction
    (Object Image : Type)
    (truth : Object)
    (thinks : Object → Prop)
    (depicts : Image → Object → Prop)
    (judgment : thinks truth)
    (noImage : ∀ i, ¬ depicts i truth)
    : ¬ (∀ x, thinks x → (∃ i, depicts i x)) ∧ (∃ x, thinks x ∧ (∀ i, ¬ depicts i x)) := by
  refine ⟨?_,⟨truth,judgment,noImage⟩⟩
  intro all
  obtain ⟨i,h⟩ := all _ judgment
  exact noImage _ h

/-- ST I. 84.7, s. c. The scope of Aristotle’s maxim. -/
theorem the_rule_requiring_an_image_for_thought_in_the_embodied_condition_does_not_extend_unchanged_to_every_mode_of_cognition
    (Kind : Type)
    (joined separated : Kind)
    (embodied thinks usesImage : Kind → Prop)
    (joinedState : embodied joined ∧ thinks joined)
    (maxim : ∀ t, embodied t → thinks t → usesImage t)
    (separatedState : thinks separated ∧ ¬ usesImage separated)
    : (thinks joined ∧ usesImage joined) ∧ ¬ (∀ t, thinks t → usesImage t) ∧ joined ≠ separated := by
  have h := the_image_requirement_for_thought_in_union_is_compatible_with_a_different_mode_of_thinking_after_separation Kind joined separated embodied thinks usesImage joinedState maxim separatedState
  exact ⟨h.1.1,h.2,fun e => separatedState.2 (e ▸ h.1.1.2)⟩

/-- ST I. 84.7, co. Aquinas’s first sign. -/
theorem interference_with_the_use_of_old_learning_supplies_stronger_evidence_than_a_failure_to_acquire_a_new_lesson
    (Stage : Type)
    (healthy impaired : Stage)
    (retained support exercises : Stage → Prop)
    (memoryCase : retained healthy ∧ retained impaired)
    (firstUse : exercises healthy ∧ support healthy)
    (impairment : ¬ support impaired ∧ ¬ exercises impaired)
    : ¬ (∀ t, retained t → exercises t) ∧ (retained impaired ∧ ¬ support impaired) ∧ healthy ≠ impaired := by
  exact ⟨fun all => impairment.2 (all _ memoryCase.2),⟨memoryCase.2,impairment.1⟩,fun e => impairment.2 (e ▸ firstUse.1)⟩

/-- ST I. 84.7, co. Self-inquiry and teaching. -/
theorem the_students_own_particular_image_can_realize_a_teachers_example_without_the_two_intellects_sharing_one_image
    (Learner Image Content : Type)
    (first second : Learner)
    (one two : Image)
    (nature : Content)
    (forms : Learner → Image → Prop)
    (depicts : Image → Content → Prop)
    (considers : Learner → Content → Prop)
    (examples : forms first one ∧ forms second two)
    (likenesses : depicts one nature ∧ depicts two nature)
    (distinctImages : one ≠ two)
    (use : ∀ p i n, forms p i → depicts i n → considers p n)
    : (considers first nature ∧ considers second nature) ∧ (∃ i j, i ≠ j ∧ depicts i nature ∧ depicts j nature) := by
  exact ⟨⟨use _ _ _ examples.1 likenesses.1,use _ _ _ examples.2 likenesses.2⟩,⟨one,two,distinctImages,likenesses⟩⟩

/-- ST I. 84.7, co. Why the particular matters. -/
theorem a_material_nature_known_as_existing_in_a_particular_supplies_the_middle_term_for_a_return_to_a_phantasm
    (Mind Content : Type)
    (learner : Mind)
    (horse : Content)
    (understands considersInParticular turnsToImage : Mind → Content → Prop)
    (grasp : understands learner horse)
    (materialObject : ∀ x f, understands x f → considersInParticular x f)
    (presentation : ∀ x f, considersInParticular x f → turnsToImage x f)
    : (considersInParticular learner horse ∧ turnsToImage learner horse) ∧ ¬ (∀ f, understands learner f → ¬ turnsToImage learner f) := by
  have h := embodied_understanding_requires_a_return_to_phantasms Mind Content learner horse understands considersInParticular turnsToImage grasp materialObject presentation
  exact ⟨⟨materialObject _ _ grasp,h⟩,fun all => all _ grasp h⟩

/-- ST I. 84.7, ad 1 Conservation and use. -/
theorem a_preserved_species_can_be_habitually_available_both_before_and_during_its_exercise
    (Stage : Type)
    (resting studying : Stage)
    (retains consultsImage considers : Stage → Prop)
    (memoryCase : retains resting ∧ retains studying)
    (occasion : ¬ consultsImage resting ∧ consultsImage studying)
    (exercise : ∀ t, considers t ↔ retains t ∧ consultsImage t)
    : (¬ considers resting ∧ considers studying) ∧ ¬ (∀ t, retains t → considers t) := by
  have n := fun h => occasion.1 ((exercise resting).1 h).2
  exact ⟨⟨n,(exercise _).2 ⟨memoryCase.2,occasion.2⟩⟩,fun all => n (all _ memoryCase.1)⟩

/-- ST I. 84.7, ad 2 Stopping the regress of further images. -/
theorem a_phantasm_already_presents_a_particular_which_an_intelligible_species_can_represent_only_generally
    (Individual Species : Type)
    (first second : Individual)
    (kind : Species)
    (representedBy : Individual → Species → Prop)
    (pictured : Individual → Prop)
    (common : representedBy first kind ∧ representedBy second kind)
    (particular : pictured first ∧ ¬ pictured second)
    : first ≠ second ∧ ¬ (∀ x y s, representedBy x s → representedBy y s → (pictured x ↔ pictured y)) := by
  exact ⟨fun e => particular.2 (e ▸ particular.1),fun all => particular.2 ((all _ _ _ common.1 common.2).1 particular.1)⟩

/-- ST I. 84.7, ad 3 Three paths from what the image presents. -/
theorem an_image_of_a_sensible_effect_can_support_thinking_of_its_cause_without_picturing_the_cause
    (Object Image : Type)
    (effect cause : Object)
    (image : Image)
    (depicts : Image → Object → Prop)
    (fromEffect : Object → Object → Prop)
    (supports : Image → Object → Prop)
    (visible : depicts image effect)
    (dependence : fromEffect effect cause)
    (bridge : ∀ i e c, depicts i e → fromEffect e c → supports i c)
    (transcendent : ∀ i, ¬ depicts i cause)
    : (supports image cause ∧ ¬ depicts image cause) ∧ ¬ (∀ i x, supports i x → depicts i x) := by
  have h := bridge _ _ _ visible dependence
  exact ⟨⟨h,transcendent _⟩,fun all => transcendent _ (all _ _ h)⟩

end Aquinas.Prima
