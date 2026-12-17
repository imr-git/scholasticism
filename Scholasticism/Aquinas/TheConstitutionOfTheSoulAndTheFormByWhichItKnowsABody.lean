import Scholasticism.Aquinas.TheBuriedStoneTheChangingRiverAndTheObjectOfNaturalScience

namespace Aquinas.Prima

/-- ST I. 84.2, arg. 1 Images made in and from the soul. -/
theorem forming_an_image_from_the_souls_own_resources_need_not_make_its_essence_the_total_content_of_the_image
    (Image Subject Body : Type)
    (first second : Image)
    (subject : Image → Subject)
    (content : Image → Body)
    (bearer : subject first = subject second)
    (images : content first ≠ content second)
    : first ≠ second ∧ ¬ (∃ readOff : Subject → Body, ∀ i, readOff (subject i) = content i) := by
  refine ⟨fun e => images (congrArg content e),?_⟩
  rintro ⟨f,h⟩
  exact images ((h first).symm.trans ((congrArg f bearer).trans (h second)))

/-- ST I. 84.2, arg. 2 Aristotle’s qualification in saying the soul is all things. -/
theorem a_capacity_for_stones_and_for_other_sensible_forms_need_not_be_a_material_composition_of_the_things_themselves
    (Object : Type)
    (stone : Object)
    (intelligible understood materialPart : Object → Prop)
    (cognition : understood stone ∧ ¬ materialPart stone)
    (scope : ∀ x, understood x → intelligible x)
    : (intelligible stone ∧ ¬ materialPart stone) ∧ ¬ (∀ x, understood x → materialPart x) := by
  exact ⟨⟨scope _ cognition.1,cognition.2⟩,fun all => cognition.2 (all _ cognition.1)⟩

/-- ST I. 84.2, arg. 3 What it means to contain a lower perfection. -/
theorem a_shared_generic_perfection_does_not_entail_possession_of_every_specific_perfection_of_what_is_lower
    (Being Feature : Type)
    (soul body : Being)
    (common specific : Feature)
    (has : Being → Feature → Prop)
    (sharing : has soul common ∧ has body common)
    (difference : has body specific ∧ ¬ has soul specific)
    : common ≠ specific ∧ ¬ (∀ f, has body f → has soul f) := by
  exact ⟨fun e => difference.2 (e ▸ sharing.1),fun all => difference.2 (all _ difference.1)⟩

/-- ST I. 84.2, s. c. The mind’s two routes in Augustine. -/
theorem the_sensory_route_to_knowledge_of_a_body_differs_from_the_minds_route_to_its_own_incorporeal_nature
    (Object : Type)
    (body mind : Object)
    (graspedBySense known investigatedByMind : Object → Prop)
    (bodyCase : graspedBySense body ∧ known body)
    (mindCase : investigatedByMind mind ∧ known mind ∧ ¬ graspedBySense mind)
    : body ≠ mind ∧ (∃ x, known x ∧ ¬ graspedBySense x) ∧ ¬ (∀ x, known x → graspedBySense x) := by
  exact ⟨fun e => mindCase.2.2 (e ▸ bodyCase.1),⟨mind,mindCase.2⟩,fun all => mindCase.2.2 (all _ mindCase.2.1)⟩

/-- ST I. 84.2, co. The elements and the composition of bone. -/
theorem the_material_principles_of_bone_do_not_determine_its_formula_without_the_ratio_of_their_combination
    (Compound Elements Ratio : Type)
    (bone other : Compound)
    (ingredients : Compound → Elements)
    (structureOf : Compound → Ratio)
    (elements : ingredients bone = ingredients other)
    (differentMix : structureOf bone ≠ structureOf other)
    : bone ≠ other ∧ ¬ (∃ infer : Elements → Ratio, ∀ x, infer (ingredients x) = structureOf x) := by
  refine ⟨fun e => differentMix (congrArg structureOf e),?_⟩
  rintro ⟨f,rule⟩
  exact differentMix ((rule bone).symm.trans ((congrArg f elements).trans (rule other)))

/-- ST I. 84.2, co. Why material likeness is insufficient. -/
theorem the_fire_outside_the_soul_counters_the_rule_that_material_identity_with_an_object_suffices_to_know_it
    (Being : Type)
    (fire : Being)
    (hasFire knowsFire : Being → Prop)
    (material : hasFire fire)
    (insensitive : ¬ knowsFire fire)
    : (∃ x, hasFire x ∧ ¬ knowsFire x) ∧ ¬ (∀ x, hasFire x → knowsFire x) := by
  exact ⟨⟨fire,material,insensitive⟩,fun all => insensitive (all _ material)⟩

/-- ST I. 84.2, co. Why the plant example matters. -/
theorem being_physically_affected_by_heat_is_not_yet_receiving_a_form_in_the_cognitive_mode_of_touch
    (Subject : Type)
    (plant animal : Subject)
    (heated sensesHeat : Subject → Prop)
    (plantCase : heated plant ∧ ¬ sensesHeat plant)
    (animalCase : heated animal ∧ sensesHeat animal)
    : plant ≠ animal ∧ (∃ x, heated x ∧ sensesHeat x) ∧ ¬ (∀ x, heated x → sensesHeat x) := by
  exact ⟨fun e => plantCase.2 (e.symm ▸ animalCase.2),⟨animal,animalCase⟩,fun all => plantCase.2 (all _ plantCase.1)⟩

/-- ST I. 84.2, co. Degrees of immaterial reception. -/
theorem distinct_particular_presentations_can_support_one_intelligible_nature_after_individuating_conditions_are_left_aside
    (Presentation Condition Essence : Type)
    (thisBody thatBody : Presentation)
    (here : Presentation → Condition)
    (knownKind : Presentation → Essence)
    (particulars : here thisBody ≠ here thatBody)
    (natureInCommon : knownKind thisBody = knownKind thatBody)
    : (thisBody ≠ thatBody ∧ knownKind thisBody = knownKind thatBody) ∧ ¬ (∀ x y, knownKind x = knownKind y → here x = here y) := by
  exact ⟨⟨fun e => particulars (congrArg here e),natureInCommon⟩,fun all => particulars (all _ _ natureInCommon)⟩

/-- ST I. 84.2, co. Why a created intellect needs more than its essence. -/
theorem comprehending_every_effect_through_ones_own_essence_requires_the_comprehensive_causality_reserved_to_god
    (Intellect : Type)
    (god soul angel : Intellect)
    (knowsAllByEssence containsAll : Intellect → Prop)
    (range : ∀ x, knowsAllByEssence x → containsAll x)
    (causality : ∀ x, containsAll x → x = god)
    (created : soul ≠ god ∧ angel ≠ god)
    (divine : containsAll god)
    : (¬ knowsAllByEssence soul ∧ ¬ knowsAllByEssence angel) ∧ (∃ x, containsAll x) ∧ (∀ x, knowsAllByEssence x → x = god) := by
  have s := knowledge_of_all_through_essence_is_unique_to_the_first_cause Intellect god soul knowsAllByEssence containsAll range causality created.1
  have a := knowledge_of_all_through_essence_is_unique_to_the_first_cause Intellect god angel knowsAllByEssence containsAll range causality created.2
  exact ⟨⟨s,a⟩,⟨god,divine⟩,fun x h => causality _ (range _ h)⟩

/-- ST I. 84.2, ad 1 The subject and its image. -/
theorem a_subject_can_be_formed_by_an_image_while_retaining_an_office_that_judges_between_images
    (Subject Image : Type)
    (thinker : Subject)
    (remembered imagined : Image)
    (bears judges : Subject → Image → Prop)
    (accurate : Image → Prop)
    (reception : bears thinker remembered ∧ bears thinker imagined)
    (evaluation : judges thinker remembered ∧ judges thinker imagined)
    (difference : accurate remembered ∧ ¬ accurate imagined)
    : remembered ≠ imagined ∧ (∃ i, bears thinker i ∧ judges thinker i ∧ ¬ accurate i) ∧ ¬ (∀ i, bears thinker i → accurate i) := by
  exact ⟨fun e => difference.2 (e ▸ difference.1),⟨imagined,reception.2,evaluation.2,difference.2⟩,fun all => difference.2 (all _ reception.2)⟩

/-- ST I. 84.2, ad 2 The force of potentially all things. -/
theorem a_faculty_can_be_in_potency_to_all_its_objects_while_one_of_them_is_not_actually_known
    (Object : Type)
    (learned unlearned : Object)
    (inRange knows : Object → Prop)
    (potency : ∀ x, inRange x)
    (difference : knows learned ∧ ¬ knows unlearned)
    : (∃ x, inRange x ∧ knows x) ∧ (∃ x, inRange x ∧ ¬ knows x) ∧ ¬ (∀ x, inRange x → knows x) := by
  exact ⟨⟨learned,potency _,difference.1⟩,⟨unlearned,potency _,difference.2⟩,fun all => difference.2 (all _ (potency _))⟩

/-- ST I. 84.2, ad 3 Finite and comprehensive likeness. -/
theorem a_finite_likeness_can_match_a_common_feature_while_a_universal_causal_exemplar_matches_every_relevant_feature
    (Feature : Type)
    (common difference : Feature)
    (creature lower divine : Feature → Prop)
    (generic : creature common ∧ lower common)
    (limit : lower difference ∧ ¬ creature difference)
    (cause : ∀ f, lower f → divine f)
    : (creature common ∧ divine common) ∧ (divine difference ∧ ¬ creature difference) ∧ ¬ (∀ f, lower f → creature f) := by
  exact ⟨⟨generic.1,cause _ generic.2⟩,⟨cause _ limit.1,limit.2⟩,fun all => limit.2 (all _ limit.1)⟩

end Aquinas.Prima
