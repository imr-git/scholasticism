import Scholasticism.Aquinas.TheTwoTestsOfMeaningInJeromesLetterAndLombardsQuotation
import Scholasticism.Aquinas.TheCraftsmansKnifeAndTheDreamersIncompleteJudgment

namespace Aquinas.Prima

/-- ST I. 85.1, arg. 1 What would have to be false. -/
theorem a_false_judgment_of_separate_existence_does_not_follow_from_focusing_on_one_of_two_jointly_present_features
    (Feature : Type)
    (colour bearing : Feature)
    (real considers denies : Feature → Prop)
    (joint : real colour ∧ real bearing)
    (focus : considers colour ∧ ¬ considers bearing)
    (neutral : ¬ denies bearing)
    : (real bearing ∧ ¬ considers bearing ∧ ¬ denies bearing) ∧ ¬ (∀ x, ¬ considers x → denies x) := by
  exact ⟨⟨joint.2,focus.2,neutral⟩,fun all => neutral (all _ focus.2)⟩

/-- ST I. 85.1, arg. 2 The matter mentioned in the definition. -/
theorem the_presence_of_matter_in_a_definition_does_not_require_the_definite_matter_of_this_single_member
    (Human Bone : Type)
    (one two : Human)
    (bone : Human → Bone)
    (fleshAndBone : Human → Prop)
    (common : fleshAndBone one ∧ fleshAndBone two)
    (eachOwn : bone one ≠ bone two)
    : (∃ x, fleshAndBone x ∧ bone x ≠ bone one) ∧ ¬ (∀ x y, fleshAndBone x → fleshAndBone y → bone x = bone y) := by
  exact ⟨⟨two,common.2,Ne.symm eachOwn⟩,fun all => eachOwn (all _ _ common.1 common.2)⟩

/-- ST I. 85.1, arg. 3 The colour analogy. -/
theorem a_likeness_between_two_cognitive_relations_does_not_alone_transfer_their_modes_of_impression
    (Channel : Type)
    (sight thinking : Channel)
    (givesObject sharesMaterialMode : Channel → Prop)
    (cognition : givesObject sight ∧ givesObject thinking)
    (modes : sharesMaterialMode sight ∧ ¬ sharesMaterialMode thinking)
    : sight ≠ thinking ∧ ¬ (∀ c, givesObject c → sharesMaterialMode c) := by
  exact ⟨fun e => modes.2 (e ▸ modes.1),fun all => modes.2 (all _ cognition.2)⟩

/-- ST I. 85.1, arg. 4 Does either intellect abstract. -/
theorem receiving_a_species_and_illuminating_a_phantasm_leave_open_the_further_operation_made_possible_by_illumination
    (Office : Type)
    (recipient agent : Office)
    (receives illuminates abstracts : Office → Prop)
    (offices : receives recipient ∧ illuminates agent)
    (passivity : ¬ abstracts recipient)
    (active : abstracts agent)
    : (receives recipient ∧ ¬ abstracts recipient) ∧ ¬ (∀ x, illuminates x → ¬ abstracts x) ∧ recipient ≠ agent := by
  exact ⟨⟨offices.1,passivity⟩,fun all => all _ offices.2 active,fun e => passivity (e.symm ▸ active)⟩

/-- ST I. 85.1, arg. 5 The two prepositions. -/
theorem thinking_a_nature_in_an_image_is_compatible_with_having_abstracted_the_species_from_that_image
    (Image : Type)
    (horse : Image)
    (sourceAtAcquisition usedAtExercise : Image → Prop)
    (history : sourceAtAcquisition horse)
    (exercise : usedAtExercise horse)
    : (sourceAtAcquisition horse ∧ usedAtExercise horse) ∧ ¬ (∀ i, usedAtExercise i → ¬ sourceAtAcquisition i) := by
  exact ⟨⟨history,exercise⟩,fun all => all _ exercise history⟩

/-- ST I. 85.1, s. c. The separability used in thought. -/
theorem the_grasp_of_a_material_feature_under_a_formal_description_can_be_shared_by_individuals_with_different_matter
    (Individual Matter Species : Type)
    (one two : Individual)
    (matter : Individual → Matter)
    (species : Individual → Species)
    (instances : species one = species two)
    (individualMatter : matter one ≠ matter two)
    : (∃ x y, species x = species y ∧ matter x ≠ matter y) ∧ ¬ (∃ determine : Species → Matter, ∀ x, determine (species x) = matter x) := by
  refine ⟨⟨one,two,instances,individualMatter⟩,?_⟩
  rintro ⟨f,h⟩
  exact individualMatter ((h one).symm.trans ((congrArg f instances).trans (h two)))

/-- ST I. 85.1, co. The human case between sense and angel. -/
theorem the_three_cognitive_grades_can_be_distinguished_by_which_two_relations_the_power_bears_to_the_body
    (Power : Type)
    (sense human angel : Power)
    (usesOrgan joinedToBody : Power → Prop)
    (senses : usesOrgan sense ∧ joinedToBody sense)
    (souls : ¬ usesOrgan human ∧ joinedToBody human)
    (angels : ¬ usesOrgan angel ∧ ¬ joinedToBody angel)
    : (sense ≠ human ∧ human ≠ angel ∧ sense ≠ angel) ∧ ¬ (∀ x, ¬ usesOrgan x → ¬ joinedToBody x) := by
  exact ⟨⟨fun e => souls.1 (e ▸ senses.1),fun e => angels.2 (e ▸ souls.2),fun e => angels.1 (e ▸ senses.1)⟩,fun all => all _ souls.1 souls.2⟩

/-- ST I. 85.1, co. The human and angelic directions. -/
theorem material_particulars_can_supply_a_common_intelligible_nature_and_a_path_to_thinking_beyond_the_particular
    (Image Content : Type)
    (phantasm : Image)
    (stone cause : Content)
    (presents : Image → Content → Prop)
    (particular : Image → Prop)
    (considersApart abstracted : Content → Image → Prop)
    (comparable : Content → Content → Prop)
    (canApproach : Content → Prop)
    (instanceCase : presents phantasm stone)
    (determinate : particular phantasm)
    (form : considersApart stone phantasm)
    (rule : ∀ i f, presents i f → particular i → considersApart f i → abstracted f i)
    (direction : comparable stone cause)
    (ascent : ∀ f z i, abstracted f i → comparable f z → canApproach z)
    : abstracted stone phantasm ∧ canApproach cause := by
  have h := abstraction_leaves_individuating_matter_out_of_consideration Image Content phantasm stone presents particular considersApart abstracted instanceCase determinate form rule
  exact ⟨h,ascent _ _ _ h direction⟩

/-- ST I. 85.1, ad 1 The colour of the apple. -/
theorem the_colour_predicate_can_be_considered_independently_of_this_apple_although_a_judgment_denying_its_presence_in_the_apple_is_false
    (Bearer Colour : Type)
    (apple cloth : Bearer)
    (red : Colour)
    (hasColour : Bearer → Colour → Prop)
    (fruit : hasColour apple red)
    (textile : hasColour cloth red)
    (distinctBearers : apple ≠ cloth)
    : ¬ (∀ x, hasColour x red → x = apple) ∧ ¬ (¬ hasColour apple red) ∧ (∃ x, x ≠ apple ∧ hasColour x red) := by
  exact ⟨fun all => distinctBearers (all _ textile).symm,fun deny => deny fruit,⟨cloth,Ne.symm distinctBearers,textile⟩⟩

/-- ST I. 85.1, ad 2 Flesh, quantity and being. -/
theorem natural_mathematical_and_transcendental_considerations_leave_different_material_conditions_out_of_their_accounts
    (Study Condition : Type)
    (natural mathematical metaphysical : Study)
    (designated sensible commonSubject : Condition)
    (requires : Study → Condition → Prop)
    (naturalCase : ¬ requires natural designated ∧ requires natural sensible)
    (mathematics : ¬ requires mathematical sensible ∧ requires mathematical commonSubject)
    (metaphysics : ¬ requires metaphysical commonSubject ∧ ¬ requires metaphysical sensible)
    : (natural ≠ mathematical ∧ mathematical ≠ metaphysical ∧ natural ≠ metaphysical) ∧ sensible ≠ commonSubject ∧ designated ≠ sensible := by
  exact ⟨⟨fun e => mathematics.1 (e ▸ naturalCase.2),fun e => metaphysics.1 (e ▸ mathematics.2),fun e => metaphysics.2 (e ▸ naturalCase.2)⟩,fun e => mathematics.1 (e.symm ▸ mathematics.2),fun e => naturalCase.1 (e.symm ▸ naturalCase.2)⟩

/-- ST I. 85.1, ad 3 Why nothing is transported into the mind. -/
theorem the_image_and_the_resulting_intelligible_likeness_can_agree_in_nature_without_being_one_form_moved_between_subjects
    (Representation Content : Type)
    (phantasm species : Representation)
    (represents : Representation → Content)
    (individualized : Representation → Prop)
    (sameKind : represents phantasm = represents species)
    (difference : individualized phantasm ∧ ¬ individualized species)
    : (represents phantasm = represents species ∧ phantasm ≠ species) ∧ ¬ (∀ x y, represents x = represents y → x = y) := by
  have d := fun e : phantasm = species => difference.2 (e ▸ difference.1)
  exact ⟨⟨sameKind,d⟩,fun all => d (all _ _ sameKind)⟩

/-- ST I. 85.1, ad 4 Illumination and abstraction. -/
theorem the_agent_and_the_phantasm_supply_complementary_conditions_for_abstracting_a_determinate_form
    (Person Kind : Type)
    (soul image : Person)
    (immateriality content : Kind)
    (actual : Person → Kind → Prop)
    (soulSide : actual soul immateriality ∧ ¬ actual soul content)
    (imageSide : actual image content ∧ ¬ actual image immateriality)
    : (actual soul immateriality ∧ actual image content) ∧ (immateriality ≠ content ∧ soul ≠ image) := by
  have h := the_soul_and_the_phantasm_have_complementary_actualities_under_immateriality_and_under_determinate_content Person Kind soul image immateriality content actual soulSide imageSide
  exact ⟨⟨soulSide.1,imageSide.1⟩,h.1⟩

/-- ST I. 85.1, ad 5 Abstraction and the return to a phantasm. -/
theorem abstraction_concerning_a_universal_and_an_exercise_of_thought_returning_to_its_particular_can_belong_to_one_act
    (Mind Content : Type)
    (learner : Mind)
    (nature : Content)
    (understands inParticular usesImage hasAbstracted : Mind → Content → Prop)
    (act : understands learner nature)
    (proper : ∀ x f, understands x f → inParticular x f)
    (access : ∀ x f, inParticular x f → usesImage x f)
    (history : hasAbstracted learner nature)
    : (hasAbstracted learner nature ∧ usesImage learner nature) ∧ ¬ (∀ x f, hasAbstracted x f → ¬ usesImage x f) := by
  have h := embodied_understanding_requires_a_return_to_phantasms Mind Content learner nature understands inParticular usesImage act proper access
  exact ⟨⟨history,h⟩,fun all => all _ _ history h⟩

end Aquinas.Prima
