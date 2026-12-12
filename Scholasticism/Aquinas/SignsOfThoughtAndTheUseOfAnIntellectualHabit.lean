import Scholasticism.Aquinas.PredictionFromACauseAndKnowledgeOfTheFutureInItself

namespace Aquinas.Prima

/-- ST I. 57.4, arg. 1 The scope of the Gospel likeness. -/
theorem similarity_in_the_absence_of_marriage_does_not_alone_transfer_a_claim_about_the_visibility_of_conscience
    (Kind : Type)
    (risen angel : Kind)
    (withoutMarriage explicitDisclosure : Kind → Prop)
    (gospel : withoutMarriage risen ∧ withoutMarriage angel)
    (test : explicitDisclosure risen ∧ ¬ explicitDisclosure angel)
    : (withoutMarriage risen ∧ withoutMarriage angel) ∧ ¬ (∀ x y, withoutMarriage x → withoutMarriage y → (explicitDisclosure x ↔ explicitDisclosure y)) := by
  exact ⟨gospel,fun all => test.2 ((all _ _ gospel.1 gospel.2).mp test.1)⟩

/-- ST I. 57.4, arg. 1 The face in Gregory’s exposition of Job. -/
theorem seeing_a_countenance_that_signifies_conscience_differs_from_observing_an_intellects_present_act_without_any_sign
    (Kind : Type)
    (disposition : Kind)
    (faceShows inferred directlyObserved : Kind → Prop)
    (gregory : faceShows disposition)
    (reading : ∀ x, faceShows x → inferred x)
    (distinction : ¬ directlyObserved disposition)
    : (faceShows disposition ∧ inferred disposition) ∧ ¬ (∀ x, inferred x → directlyObserved x) := by
  have h := reading _ gregory
  exact ⟨⟨gregory,h⟩,fun all => distinction (all _ h)⟩

/-- ST I. 57.4, arg. 2 From visible figure to intelligible species. -/
theorem seeing_the_species_in_an_intellect_would_disclose_a_current_thought_only_if_possession_determined_its_present_use
    (Kind : Type)
    (considering resting : Kind)
    (possesses uses : Kind → Prop)
    (species : possesses considering ∧ possesses resting)
    (variation : uses considering ∧ ¬ uses resting)
    : considering ≠ resting ∧ ¬ (∀ k, possesses k → uses k) := by
  exact ⟨fun e => variation.2 (e ▸ variation.1),fun all => variation.2 (all _ species.2)⟩

/-- ST I. 57.4, arg. 3 A proposed inference from the imagination. -/
theorem greater_likeness_to_an_intellectual_object_does_not_supply_the_bodily_sign_through_which_an_image_was_detected
    (Kind : Type)
    (image thought : Kind)
    (affinity : Kind → Nat)
    (hasSign knownFromSign : Kind → Prop)
    (comparison : affinity image < affinity thought)
    (evidence : hasSign image ∧ knownFromSign image)
    (inner : ¬ hasSign thought)
    (trace : ∀ x, knownFromSign x → hasSign x)
    : (affinity image < affinity thought ∧ ¬ knownFromSign thought) ∧ ¬ (∀ x y, affinity x < affinity y → knownFromSign x → knownFromSign y) := by
  have n := fun k => inner (trace _ k)
  exact ⟨⟨comparison,n⟩,fun all => n (all _ _ comparison evidence.2)⟩

/-- ST I. 57.4, s. c. Who searches the heart?. -/
theorem jeremiahs_claim_about_searching_the_heart_excludes_the_angels_possession_of_the_same_divine_prerogative
    (Person : Type)
    (angel god : Person)
    (searches : Person → Prop)
    (testimony : searches god)
    (proper : ∀ x, searches x → x = god)
    (creature : angel ≠ god)
    : (searches god ∧ ¬ searches angel) ∧ ¬ (∀ x, searches x) := by
  have n := fun h => creature (proper _ h)
  exact ⟨⟨testimony,n⟩,fun all => n (all _)⟩

/-- ST I. 57.4, co. Face, pulse and outward action. -/
theorem knowledge_of_a_disposition_from_a_sign_can_increase_when_a_subtler_observer_distinguishes_states_the_coarser_sign_does_not
    (Person Kind : Type)
    (first second : Person)
    (coarse fine state : Person → Kind)
    (readFine : Kind → Kind)
    (same : coarse first = coarse second)
    (difference : state first ≠ state second)
    (read : readFine (fine first) = state first ∧ readFine (fine second) = state second)
    : (fine first ≠ fine second) ∧ ¬ (∃ decode : Kind → Kind, decode (coarse first) = state first ∧ decode (coarse second) = state second) := by
  have n := a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each Person Kind first second coarse state same difference
  exact ⟨fun e => difference (read.1.symm.trans ((congrArg readFine e).trans read.2)),n⟩

/-- ST I. 57.4, co. What Augustine reconsiders. -/
theorem observing_an_instance_of_knowledge_does_not_discriminate_between_the_two_mechanisms_left_open_in_augustines_reconsideration
    (Kind : Type)
    (signAccount spiritualAccount : Kind)
    (explainsObservation usesBody : Kind → Prop)
    (shared : explainsObservation signAccount ∧ explainsObservation spiritualAccount)
    (contrast : usesBody signAccount ∧ ¬ usesBody spiritualAccount)
    : (∃ m, explainsObservation m ∧ usesBody m) ∧ (∃ m, explainsObservation m ∧ ¬ usesBody m) ∧ ¬ (∀ m, explainsObservation m → usesBody m) := by
  exact ⟨⟨_,shared.1,contrast.1⟩,⟨_,shared.2,contrast.2⟩,fun all => contrast.2 (all _ shared.2)⟩

/-- ST I. 57.4, co. The voluntary exercise of a habit. -/
theorem the_will_can_withhold_the_use_of_a_known_habit_so_that_access_to_the_habit_does_not_expose_which_thought_is_exercised
    (Kind : Type)
    (hidden : Kind)
    (readNaturally signs direct : Kind → Prop)
    (habitWhenConsidering habitWhenRefraining : Kind)
    (sameHabit : habitWhenConsidering = habitWhenRefraining)
    (routes : ∀ x, readNaturally x → signs x ∨ direct x)
    (exclusive : ∀ x, ¬ direct x)
    (concealed : ¬ signs hidden)
    : habitWhenConsidering = habitWhenRefraining ∧ ¬ readNaturally hidden := by
  exact ⟨sameHabit,signs_of_thought_and_unmanifested_free_thought Kind readNaturally signs direct routes exclusive hidden concealed⟩

/-- ST I. 57.4, co. The premise about the end of the rational will. -/
theorem if_immediate_access_to_another_rational_will_requires_interior_rule_then_its_reservation_to_god_excludes_a_second_created_reader
    (Person : Type)
    (god observer chooser : Person)
    (reachesInterior knowsOtherInItself : Person → Person → Prop)
    (different : observer ≠ god)
    (other : observer ≠ chooser)
    (endOfWill : ∀ x, reachesInterior x chooser → x = god)
    (required : ∀ x, x ≠ chooser → knowsOtherInItself x chooser → reachesInterior x chooser)
    : ¬ knowsOtherInItself observer chooser ∧ ¬ reachesInterior observer chooser := by
  have n := fun h => different (endOfWill _ h)
  exact ⟨fun k => n (required _ other k),n⟩

/-- ST I. 57.4, ad 1 The two impediments and the brightness of the body. -/
theorem removal_of_bodily_opacity_can_disclose_glory_while_a_voluntarily_hidden_thought_remains_unmanifested
    (Person Kind : Type)
    (first second : Person)
    (glory secret : Person → Kind)
    (sameGlory : glory first = glory second)
    (choice : secret first ≠ secret second)
    : ¬ (∃ decode : Kind → Kind, decode (glory first) = secret first ∧ decode (glory second) = secret second) := by
  exact a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each Person Kind first second glory secret sameGlory choice

/-- ST I. 57.4, ad 2 Rank, stock and use. -/
theorem the_degree_of_generality_of_possessed_species_does_not_determine_the_object_a_knower_is_presently_considering
    (Person Kind : Type)
    (left right : Person)
    (stock exercise : Person → Kind)
    (same : stock left = stock right)
    (variation : exercise left ≠ exercise right)
    : ¬ (∃ decode : Kind → Kind, decode (stock left) = exercise left ∧ decode (stock right) = exercise right) := by
  exact a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each Person Kind left right stock exercise same variation

/-- ST I. 57.4, ad 3 A sensitive appetite governed in different ways. -/
theorem the_same_sensory_impression_can_be_followed_by_opposite_rational_uses_even_when_the_impression_itself_is_known
    (Person Kind : Type)
    (follows resists : Person)
    (impression : Person → Kind)
    (consents : Person → Prop)
    (common : impression follows = impression resists)
    (responses : consents follows ∧ ¬ consents resists)
    : follows ≠ resists ∧ ¬ (∃ rule : Kind → Prop, (∀ a, rule (impression a) ↔ consents a)) := by
  refine ⟨fun e => responses.2 (e ▸ responses.1),?_⟩
  rintro ⟨rule,law⟩
  exact responses.2 ((law resists).mp (common ▸ ((law follows).mpr responses.1)))

end Aquinas.Prima
