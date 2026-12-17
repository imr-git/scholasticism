import Scholasticism.Lombard.AppropriationArguments
import Scholasticism.Aquinas.TheFarmersOfficeTheRibAndThePossibilitiesOfTheFirstCreation

namespace Aquinas.Prima

/-- ST I. 93.1, arg. 1 Isaiah’s question about an image. -/
theorem the_prophets_question_about_a_work_made_by_a_craftsman_does_not_exhaust_every_kind_of_image
    (Thing : Type)
    (figure mind : Thing)
    (carved compared livingImage : Thing → Prop)
    (work : carved figure ∧ compared figure)
    (context : ∀ x, compared x → carved x)
    (mindCase : livingImage mind ∧ ¬ carved mind)
    : (compared figure ∧ ¬ compared mind) ∧ ¬ (∀ x, livingImage x → compared x) := by
  have no := fun yes => mindCase.2 (context _ yes)
  exact ⟨⟨work.2,no⟩,fun all => no (all _ mindCase.1)⟩

/-- ST I. 93.1, arg. 2 Two Pauline predications. -/
theorem the_sons_exclusive_title_as_perfect_image_can_coexist_with_the_apostles_image_predication_of_a_created_human
    (Subject : Type)
    (human son : Subject)
    (image madeTo perfect : Subject → Prop)
    (genesis : madeTo human)
    (paul : image human)
    (creature : human ≠ son)
    (title : perfect son)
    (only : ∀ x, perfect x → x = son)
    : (perfect son ∧ ¬ perfect human) ∧ (∃ x, madeTo x ∧ image x) ∧ ¬ (∀ x, image x → x = son) := by
  have common := Lombard.being_made_to_the_image_does_not_exclude_being_called_an_image human son image madeTo genesis paul creature
  exact ⟨⟨title,fun p => creature (only _ p)⟩,common⟩

/-- ST I. 93.1, arg. 3 The scope of Hilary’s two definitions. -/
theorem hilarys_equal_image_distinguishes_the_son_from_the_original_while_leaving_the_creature_outside_this_specific_relation
    (Person Essence : Type)
    (son father human : Person)
    (perfectImage : Person → Person → Prop)
    (nature : Person → Essence)
    (image : perfectImage son father)
    (other : ∀ x, ¬ perfectImage x x)
    (shared : ∀ x y, perfectImage x y → nature x = nature y)
    (creature : nature human ≠ nature father)
    : (son ≠ father ∧ nature son = nature father) ∧ ¬ perfectImage human father := by
  have h := Lombard.being_someones_image_presupposes_a_distinction_from_the_original_it_manifests son father perfectImage nature image other shared
  exact ⟨h,fun claim => creature (shared _ _ claim)⟩

/-- ST I. 93.1, s. c. The plural address in Genesis. -/
theorem genesis_assigns_an_exemplar_to_the_human_creature_without_reversing_the_direction_of_its_making
    (Subject : Type)
    (human divine : Subject)
    (madeTo : Subject → Subject → Prop)
    (created : Subject → Prop)
    (text : madeTo human divine)
    (origin : ∀ x y, madeTo x y → created x)
    (uncreated : ¬ created divine)
    : (madeTo human divine ∧ ¬ madeTo divine human) ∧ human ≠ divine := by
  exact ⟨⟨text,fun reverse => uncreated (origin _ _ reverse)⟩,fun eq => uncreated (eq ▸ origin _ _ text)⟩

/-- ST I. 93.1, co. Two eggs, a mirror and a partridge. -/
theorem the_two_eggs_and_the_mirror_make_independent_tests_of_the_relation_between_image_likeness_and_equality
    (Thing : Type)
    (first second reflection person partridge hen : Thing)
    (resembles derived image equal : Thing → Thing → Prop)
    (eggs : resembles first second ∧ equal first second ∧ ¬ derived first second)
    (mirror : image reflection person ∧ ¬ equal reflection person)
    (criterion : ∀ x y, image x y ↔ resembles x y ∧ derived x y)
    (birds : resembles partridge hen ∧ ¬ equal partridge hen)
    : (¬ (∀ x y, equal x y → resembles x y → image x y) ∧ ¬ (∀ x y, image x y → equal x y)) ∧ ¬ (∀ x y, resembles x y → equal x y) := by
  have examples := augustines_equal_eggs_are_a_counterexample_to_inferring_image_from_equality_and_resemblance Thing first second reflection person resembles derived image equal eggs mirror criterion
  exact ⟨examples,fun all => birds.2 (all _ _ birds.1)⟩

/-- ST I. 93.1, co. An image ordered to its exemplar. -/
theorem the_derivation_of_a_human_likeness_and_the_gap_from_its_exemplar_support_an_imperfect_image
    (Subject : Type)
    (human god : Subject)
    (resembles derived image perfect equal : Subject → Subject → Prop)
    (likeness : resembles human god)
    (origin : derived human god)
    (meaning : ∀ x y, resembles x y → derived x y → image x y)
    (equality : ∀ x y, perfect x y → equal x y)
    (surpasses : ¬ equal human god)
    : (image human god ∧ ¬ perfect human god) ∧ ¬ (∀ x y, image x y → perfect x y) := by
  have case1 := derivative_likeness_can_be_an_imperfect_image Subject human god resembles derived image perfect equal likeness origin meaning equality surpasses
  exact ⟨case1,fun every => case1.2 (every _ _ case1.1)⟩

/-- ST I. 93.1, ad 1 The maker of each likeness. -/
theorem the_human_artisan_and_the_divine_maker_are_assigned_to_different_images_in_the_answer_to_isaiah
    (Image : Type)
    (idol mind : Image)
    (humanWork divineWork adequate living : Image → Prop)
    (idolCase : humanWork idol)
    (prophetic : ∀ x, humanWork x → ¬ adequate x)
    (createdMind : divineWork mind ∧ living mind ∧ ¬ humanWork mind)
    : (¬ adequate idol ∧ living mind ∧ divineWork mind) ∧ ¬ (∀ x, divineWork x → humanWork x) := by
  exact ⟨⟨prophetic _ idolCase,createdMind.2.1,createdMind.1⟩,fun all => createdMind.2.2 (all _ createdMind.1)⟩

/-- ST I. 93.1, ad 2 The emperor’s coin in Augustine’s sermon. -/
theorem a_royal_son_and_a_stamped_coin_can_represent_one_ruler_without_sharing_one_mode_of_nature
    (Subject Essence : Type)
    (king son coin human : Subject)
    (nature : Subject → Essence)
    (depicts aware : Subject → Prop)
    (represent : depicts son ∧ depicts coin)
    (birth : nature son = nature king)
    (metal : nature coin ≠ nature king)
    (mind : aware human ∧ ¬ aware coin)
    : ((depicts son ∧ nature son = nature king) ∧ (depicts coin ∧ nature coin ≠ nature king)) ∧ son ≠ coin ∧ human ≠ coin ∧ ¬ (∀ x, depicts x → nature x = nature king) := by
  exact ⟨⟨⟨represent.1,birth⟩,represent.2,metal⟩,fun eq => metal (eq ▸ birth),fun eq => mind.2 (eq ▸ mind.1),fun all => metal (all _ represent.2)⟩

/-- ST I. 93.1, ad 3 The respects under which something is one. -/
theorem agreement_by_proportion_between_creator_and_creature_can_survive_the_denial_of_one_species_or_one_numerical_being
    (Being Species : Type)
    (human god : Being)
    (species : Being → Species)
    (proportional : Being → Being → Prop)
    (analogy : proportional human god)
    (difference : species human ≠ species god)
    : (proportional human god ∧ human ≠ god) ∧ ¬ (∀ x y, proportional x y → species x = species y) := by
  exact ⟨⟨analogy,fun eq => difference (congrArg species eq)⟩,fun all => difference (all _ _ analogy)⟩

end Aquinas.Prima
