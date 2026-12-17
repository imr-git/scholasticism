import Scholasticism.Lombard.RelationalReferenceArguments
import Scholasticism.Aquinas.ReasonGraceAndTheImageOfTheBlessed

namespace Aquinas.Prima

/-- ST I. 93.5, arg. 1 The one image in the profession addressed to Peter. -/
theorem fulgentiuss_common_model_for_the_three_persons_blocks_a_difference_of_natures_without_collapsing_the_persons
    (Person Essence Model : Type)
    (father son spirit : Person)
    (common : Model)
    (nature : Person → Essence)
    (exemplar : Person → Model)
    (unequal : Essence → Essence → Prop)
    (three : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    (one : exemplar father = common ∧ exemplar son = common ∧ exemplar spirit = common)
    (limit : ∀ x y, unequal (nature x) (nature y) → exemplar x ≠ exemplar y)
    : (father ≠ son ∧ ¬ unequal (nature father) (nature son)) ∧ (father ≠ spirit ∧ ¬ unequal (nature father) (nature spirit)) ∧ (son ≠ spirit ∧ ¬ unequal (nature son) (nature spirit)) := by
  have h := Lombard.fulgentiuss_singular_image_excludes_unequal_divine_natures_with_the_added_premise_about_their_exemplars father son spirit common nature exemplar unequal three one limit
  exact ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2.1,h.2.2.1⟩,h.1.2.2,h.2.2.2⟩

/-- ST I. 93.5, arg. 2 What the three cited accounts establish. -/
theorem sharing_the_goodness_of_an_exemplar_preserves_the_difference_between_the_uncreated_model_and_its_created_participant
    (Subject Good : Type)
    (god human : Subject)
    (relevant : Good → Prop)
    (possesses : Subject → Good → Prop)
    (created : Subject → Prop)
    (participates : ∀ g, relevant g → possesses god g ∧ possesses human g)
    (origin : ¬ created god ∧ created human)
    : (∀ g, relevant g → possesses human g) ∧ human ≠ god ∧ ¬ (∀ x y, (∀ g, relevant g → (possesses x g ↔ possesses y g)) → (created x ↔ created y)) := by
  refine ⟨fun g r => (participates _ r).2,fun e => origin.1 (e ▸ origin.2),?_⟩
  intro rule
  have same : ∀ g, relevant g → (possesses god g ↔ possesses human g) := fun g r => ⟨fun _ => (participates _ r).2,fun _ => (participates _ r).1⟩
  exact origin.1 ((rule _ _ same).mpr origin.2)

/-- ST I. 93.5, arg. 3 The limit on a natural inference. -/
theorem knowing_ones_own_created_mind_cannot_by_itself_identify_a_divine_property_that_the_causal_power_of_all_three_has_in_common
    (Claim : Type)
    (creation origin : Claim)
    (natural viaEffect common personal : Claim → Prop)
    (route : ∀ k, natural k → viaEffect k)
    (rangeOfEffect : ∀ k, viaEffect k → common k)
    (property : ∀ k, personal k → ¬ common k)
    (sample : natural creation ∧ personal origin)
    : (natural creation ∧ ¬ natural origin) ∧ creation ≠ origin := by
  have h := the_inference_from_a_created_effect_cannot_single_out_a_personal_property_when_its_causal_power_is_common Claim creation origin natural viaEffect common personal route rangeOfEffect property sample
  exact ⟨⟨sample.1,h.1.2⟩,fun e => h.1.2 (e ▸ sample.1)⟩

/-- ST I. 93.5, arg. 4 The Son as the Image. -/
theorem the_sons_proper_title_image_and_the_fathers_place_as_his_original_do_not_decide_which_model_human_creation_follows
    (Person Essence : Type)
    (father son : Person)
    (common : Essence)
    (nature : Person → Essence)
    (imageOf : Person → Person → Prop)
    (witness : imageOf son father)
    (roles : ∀ i p, imageOf i p → i = son ∧ p = father)
    (distinct : father ≠ son)
    (shared : nature son = nature father)
    (model : nature father = common)
    : (imageOf son father ∧ ¬ (∃ p, imageOf father p)) ∧ nature son = common ∧ nature father = common := by
  have h := Lombard.the_fathers_being_the_original_of_the_image_does_not_make_him_a_second_image father son nature imageOf witness roles distinct shared
  exact ⟨h.1,shared.trans model,model⟩

/-- ST I. 93.5, s. c. Let us make. -/
theorem hilarys_distinction_of_the_speaker_and_the_one_addressed_does_not_require_two_exemplars_of_human_creation
    (Person Model : Type)
    (speaker addressed : Person)
    (model : Person → Model)
    (invites : Person → Person → Prop)
    (verse : invites speaker addressed)
    (address : ∀ x y, invites x y → x ≠ y)
    (common : model speaker = model addressed)
    : (speaker ≠ addressed ∧ model speaker = model addressed) ∧ ¬ (∀ x y, model x = model y → x = y) := by
  have d := address _ _ verse
  exact ⟨⟨d,common⟩,fun each => d (each _ _ common)⟩

/-- ST I. 93.5, co. Essence and relations of origin. -/
theorem the_minds_imitation_of_intellectual_nature_can_also_represent_relations_of_origin_when_word_and_love_supply_the_comparison
    (Mind : Type)
    (human : Mind)
    (imitates operations portrays : Mind → Prop)
    (givenNature : imitates human)
    (mode : ∀ x, imitates x → operations x)
    (revelation : ∀ x, operations x → portrays x)
    : (imitates human ∧ portrays human) ∧ ¬ (∀ x, imitates x → ¬ portrays x) := by
  have h := a_likeness_of_intellectual_nature_can_represent_procession Mind human imitates operations portrays givenNature mode revelation
  exact ⟨h,fun disjoint => disjoint _ h.1 h.2⟩

/-- ST I. 93.5, co. Cajetan distinguishes the known and believed premises. -/
theorem the_shared_natural_account_admits_two_assignments_until_the_revealed_trinitarian_premise_selects_the_reading_of_personal_relations
    (Reading : Type)
    (full bare : Reading)
    (natural personal : Reading → Prop)
    (common : natural full ∧ natural bare)
    (revelation : personal full ∧ ¬ personal bare)
    : (natural full ∧ personal full) ∧ (natural bare ∧ ¬ personal bare) ∧ ¬ (∀ r, natural r → personal r) ∧ full ≠ bare := by
  exact ⟨⟨common.1,revelation.1⟩,⟨common.2,revelation.2⟩,fun all => revelation.2 (all _ common.2),fun e => revelation.2 (e ▸ revelation.1)⟩

/-- ST I. 93.5, ad 1 Joint reply to objections one and two. -/
theorem a_common_perfection_and_its_personal_derivation_can_be_represented_in_one_image_so_neither_of_the_first_two_objections_establishes_exclusion
    (Mind : Type)
    (human : Mind)
    (representsNature innerActs representsOrigin : Mind → Prop)
    (createdImage : representsNature human)
    (operation : ∀ x, representsNature x → innerActs x)
    (divineModel : ∀ x, innerActs x → representsOrigin x)
    : (∃ x, representsNature x ∧ representsOrigin x) ∧ ¬ (∀ x, representsNature x → ¬ representsOrigin x) := by
  have h := the_minds_imitation_of_intellectual_nature_can_also_represent_relations_of_origin_when_word_and_love_supply_the_comparison Mind human representsNature innerActs representsOrigin createdImage operation divineModel
  exact ⟨⟨human,h.1⟩,h.2⟩

/-- ST I. 93.5, ad 3 What is seen and what is believed. -/
theorem seeing_the_triad_in_ones_own_mind_and_believing_the_divine_trinity_have_different_objects_and_epistemic_conditions
    (Object : Type)
    (mind god : Object)
    (sees believes : Object → Prop)
    (images : Object → Object → Prop)
    (experience : sees mind)
    (faith : believes god ∧ ¬ sees god)
    (likeness : images mind god)
    : (sees mind ∧ believes god ∧ mind ≠ god) ∧ ¬ (∀ x y, sees x → images x y → sees y) := by
  exact ⟨⟨experience,faith.1,fun e => faith.2 (e ▸ experience)⟩,fun each => faith.2 (each _ _ experience likeness)⟩

/-- ST I. 93.5, ad 4 Two answers to the personal reading. -/
theorem the_plural_our_and_the_essential_equality_of_father_and_son_exclude_making_the_son_alone_the_created_minds_exemplar
    (Subject Essence : Type)
    (human son father other : Subject)
    (nature : Subject → Essence)
    (image madeTo speaker : Subject → Prop)
    (imageOf like : Subject → Subject → Prop)
    (genesis : madeTo human)
    (apostle : image human)
    (creature : human ≠ son)
    (voice : speaker other)
    (distinct : other ≠ father)
    (personal : imageOf son father)
    (uniqueSource : ∀ x, imageOf son x → x = father)
    (equal : nature son = nature father)
    (resembles : like human son)
    (basis : ∀ x y z, like x y → nature y = nature z → like x z)
    : (like human son ∧ like human father) ∧ ¬ (∀ x, speaker x → imageOf son x) ∧ imageOf son father := by
  have h := Lombard.the_pauline_image_predicate_and_the_plural_possessive_make_two_independent_objections_to_restricting_the_image_to_the_son human son father other image madeTo speaker imageOf genesis apostle creature voice distinct personal uniqueSource
  exact ⟨⟨resembles,basis _ _ _ resembles equal⟩,h.2.2.2,h.2.2.1⟩

/-- ST I. 93.5, ad 4 Two senses of made to. -/
theorem the_terminus_of_a_work_can_be_a_created_image_even_when_its_exemplar_remains_uncreated
    (Subject : Type)
    (model likeness human : Subject)
    (created : Subject → Prop)
    (inMind madeTo : Subject → Subject → Prop)
    (uncreated : ¬ created model)
    (copy : madeTo likeness model)
    (dependent : ∀ x y, madeTo x y → created x)
    (internal : inMind likeness human)
    : (inMind likeness human ∧ created likeness) ∧ (madeTo likeness model ∧ ¬ madeTo model likeness) ∧ likeness ≠ model := by
  have h := Lombard.the_uncreated_exemplar_and_the_created_likeness_in_the_mind_stand_at_different_ends_of_the_relation_of_portrayal model likeness human created inMind madeTo uncreated copy dependent internal
  exact ⟨⟨h.1.2.1,h.1.1⟩,h.2.1,h.1.2.2⟩

end Aquinas.Prima
