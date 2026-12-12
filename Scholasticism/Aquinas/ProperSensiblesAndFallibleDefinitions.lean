import Scholasticism.Aquinas.TheActorTheDiagonalAndTheBentOar

namespace Aquinas.Prima

/-- ST I. 17.2, arg. 1 What can be demanded of a sense?. -/
theorem accurate_reporting_of_the_sensory_affection_excludes_error_about_the_affection_itself
    (Kind : Type)
    (throughWater : Kind)
    (affection reported : Kind → Kind)
    (correctAboutAffection : Kind → Prop)
    (report : reported throughWater = affection throughWater)
    (criterion : ∀ s, reported s = affection s → correctAboutAffection s)
    : correctAboutAffection throughWater := criterion _ report

/-- ST I. 17.2, arg. 2 Is imagination the source of falsity?. -/
theorem a_restriction_to_proper_sensation_leaves_open_error_on_an_imaginative_presentation
    (Kind : Type)
    (percept imagined : Kind)
    (properSensation imagination reliable : Kind → Prop)
    (states : properSensation percept ∧ imagination imagined ∧ ¬ properSensation imagined)
    (criterion : ∀ x, properSensation x → reliable x)
    : reliable percept ∧ (∃ x, imagination x ∧ ¬ properSensation x) := ⟨criterion _ states.1,⟨imagined,states.2⟩⟩

/-- ST I. 17.2, arg. 3 Does a sense combine subject and predicate?. -/
theorem falsity_restricted_to_recognized_propositional_assessment_would_be_absent_from_bare_sensation
    (Kind : Type)
    (percept : Kind)
    (makesPredication falseAsJudgment : Kind → Prop)
    (simple : ¬ makesPredication percept)
    (restriction : ∀ x, falseAsJudgment x → makesPredication x)
    : ¬ falseAsJudgment percept := fun h => simple (restriction _ h)

/-- ST I. 17.2, s. c. Augustine on likeness and mistaken identity. -/
theorem a_resembling_sound_or_visible_object_can_be_taken_for_an_absent_original
    (Kind : Type)
    (appearance original : Kind)
    (resembles : Kind → Kind → Prop)
    (identifiedAs : Kind → Kind)
    (originalPresent : Kind → Prop)
    (presentation : resembles appearance original ∧ identifiedAs appearance = original)
    (absence : ¬ originalPresent original)
    : resembles appearance original ∧ ¬ originalPresent (identifiedAs appearance) := ⟨presentation.1,presentation.2 ▸ absence⟩

/-- ST I. 17.2, co. Color, shape and an individual seen. -/
theorem error_about_a_proper_sensible_requires_a_failure_of_the_ordinary_conditions_of_reception
    (Kind : Type)
    (taste : Kind)
    (proper healthy faithful errorState : Kind → Prop)
    (normal : ∀ x, proper x → healthy x → faithful x)
    (error : ∀ x, errorState x → ¬ faithful x)
    (application : proper taste ∧ errorState taste)
    : ¬ healthy taste := sensory_error_and_the_proper_object Kind proper healthy faithful errorState normal error taste application.1 application.2

/-- ST I. 17.2, co. Why a healthy organ does not settle every identification. -/
theorem a_healthy_sense_can_be_accurate_about_color_and_mistaken_about_its_colored_bearer
    (Person Kind : Type)
    (seenObject : Person)
    (actualColor estimatedColor actualIdentity estimatedIdentity : Person → Kind)
    (healthy : Prop)
    (organ : healthy)
    (color : estimatedColor seenObject = actualColor seenObject)
    (identity : estimatedIdentity seenObject ≠ actualIdentity seenObject)
    : healthy ∧ estimatedColor seenObject = actualColor seenObject ∧ ¬ (∀ x, estimatedColor x = actualColor x → estimatedIdentity x = actualIdentity x) := ⟨organ,color,fun h => identity (h _ color)⟩

/-- ST I. 17.2, ad 1 Two judgments about the oar. -/
theorem the_bent_oar_distinguishes_a_correct_report_of_an_experience_from_an_incorrect_report_of_an_object
    (Kind : Type)
    (imageReport affection oarShape : Kind)
    (honest : imageReport = affection)
    (discrepancy : affection ≠ oarShape)
    : imageReport = affection ∧ imageReport ≠ oarShape := ⟨honest,fun e => discrepancy (honest.symm.trans e)⟩

/-- ST I. 17.2, ad 2 The other translation and the image of an absent thing. -/
theorem an_image_retained_in_absence_cannot_by_itself_establish_the_presence_of_its_original
    (Kind : Type)
    (dreamedPerson : Kind)
    (imagined present : Kind → Prop)
    (dream : imagined dreamedPerson ∧ ¬ present dreamedPerson)
    : ¬ (∀ x, imagined x → present x) := fun h => dream.2 (h _ dream.1)

/-- ST I. 17.2, ad 3 In what sense is the third objection right?. -/
theorem a_discrepant_sensory_apprehension_can_lack_reflexive_recognition_of_its_own_error
    (Kind : Type)
    (percept : Kind)
    (compares recognizesError : Kind → Prop)
    (represented actual : Kind → Kind)
    (mismatch : represented percept ≠ actual percept)
    (simple : ¬ compares percept)
    (recognition : ∀ x, recognizesError x → compares x)
    : represented percept ≠ actual percept ∧ ¬ recognizesError percept := ⟨mismatch,fun h => simple (recognition _ h)⟩

/-- ST I. 17.3, arg. 1 What does the person in error understand?. -/
theorem augustines_denial_of_understanding_concerns_the_very_point_on_which_a_person_is_mistaken
    (Kind : Type)
    (mistakenPoint otherPoint : Kind)
    (errsOn understands : Kind → Prop)
    (error : errsOn mistakenPoint)
    (limitation : ∀ f, errsOn f → ¬ understands f)
    (elsewhere : understands otherPoint)
    : ¬ understands mistakenPoint ∧ understands otherPoint ∧ mistakenPoint ≠ otherPoint := ⟨limitation _ error,elsewhere,fun e => limitation _ error (e ▸ elsewhere)⟩

/-- ST I. 17.3, arg. 2 Aristotle on intellect being right. -/
theorem unrestricted_infallibility_follows_only_if_every_intellectual_operation_counts_as_intellect_in_the_restricted_sense
    (Kind : Type)
    (act : Kind)
    (intellectual immediate right : Kind → Prop)
    (operation : intellectual act)
    (transfer : ∀ x, intellectual x → immediate x)
    (infallibility : ∀ x, immediate x → right x)
    : right act := infallibility _ (transfer _ operation)

/-- ST I. 17.3, s. c. Aristotle on combining thoughts. -/
theorem combination_in_a_thinking_subject_allows_a_false_predication_about_an_understood_thing
    (Person Kind : Type)
    (subjectItem : Person)
    (feature : Kind)
    (attributed holds falsePredication : Person → Kind → Prop)
    (combination : attributed subjectItem feature)
    (absent : ¬ holds subjectItem feature)
    (error : ∀ x f, attributed x f → ¬ holds x f → falsePredication x f)
    : falsePredication subjectItem feature := error _ _ combination absent

/-- ST I. 17.3, co. Essence and an attribute that may fail. -/
theorem a_true_grasp_of_what_a_thing_is_does_not_secure_every_subsequent_predication
    (Person Kind : Type)
    (person : Person)
    (feature : Kind)
    (grasped : Person → Prop)
    (attributed holds falsePredication : Person → Kind → Prop)
    (understood : grasped person)
    (affirmation : attributed person feature)
    (lack : ¬ holds person feature)
    (error : ∀ x f, attributed x f → ¬ holds x f → falsePredication x f)
    : grasped person ∧ falsePredication person feature := false_composition_can_follow_simple_apprehension Person Kind person feature grasped attributed holds falsePredication understood affirmation lack error

/-- ST I. 17.3, co. The circle applied to a human and the rational quadruped. -/
theorem a_coherent_definition_can_be_wrongly_applied_while_an_inconsistent_definition_has_no_instance
    (Kind : Type)
    (circle human : Kind)
    (circular rational quadruped : Kind → Prop)
    (figure : circular circle ∧ ¬ circular human)
    (division : ∀ x, rational x → ¬ quadruped x)
    : (∃ x, circular x) ∧ ¬ circular human ∧ ¬ (∃ x, rational x ∧ quadruped x) := ⟨⟨circle,figure.1⟩,figure.2,fun ⟨x,r,q⟩ => division _ r q⟩

/-- ST I. 17.3, ad 1 The proper sense of understanding. -/
theorem a_demonstrated_conclusion_and_an_undemonstrated_error_can_occur_in_the_same_intellect
    (Kind : Type)
    (demonstratedClaim mistakenClaim : Kind)
    (demonstrates believes trueClaim : Kind → Prop)
    (grasp : demonstrates demonstratedClaim)
    (correctness : ∀ x, demonstrates x → trueClaim x)
    (error : believes mistakenClaim ∧ ¬ trueClaim mistakenClaim)
    : trueClaim demonstratedClaim ∧ ¬ demonstrates mistakenClaim ∧ ¬ (∀ x, believes x → trueClaim x) := ⟨correctness _ grasp,fun h => error.2 (correctness _ h),fun h => error.2 (h _ error.1)⟩

/-- ST I. 17.3, ad 2 Self-evident principles and their terms. -/
theorem understanding_the_terms_of_a_per_se_principle_discloses_the_predicate_contained_in_the_subjects_account
    (Person Kind : Type)
    (subjectItem : Person)
    (feature : Kind)
    (fitsDefinition : Person → Prop)
    (included : Kind → Prop)
    (holds : Person → Kind → Prop)
    (application : fitsDefinition subjectItem)
    (analysis : included feature)
    (resolution : ∀ x f, fitsDefinition x → included f → holds x f)
    : holds subjectItem feature := resolution _ _ application analysis

end Aquinas.Prima
