import Scholasticism.Aquinas.TheSingularSubjectOfRationalAction

namespace Aquinas.Prima

/-- ST I. 29.2, arg. 1 The scope of the Greek usage cited by Boethius. -/
theorem two_terms_with_the_same_extension_on_rational_subjects_need_not_have_the_same_unrestricted_extension
    (Kind : Type)
    (horse : Kind)
    (rational hypostasis personal : Kind → Prop)
    (usage : ∀ x, rational x → (hypostasis x ↔ personal x))
    (animalCase : hypostasis horse ∧ ¬ personal horse)
    : (∀ x, rational x → (hypostasis x ↔ personal x)) ∧ ¬ (∀ x, hypostasis x ↔ personal x) := ⟨usage,fun h => animalCase.2 ((h horse).mp animalCase.1)⟩

/-- ST I. 29.2, arg. 2 Three persons and three subsistences. -/
theorem the_joint_use_of_two_plural_formulas_identifies_their_meaning_only_if_common_reference_suffices
    (Kind : Type)
    (persons subsistences : Kind)
    (names sense : Kind → Kind)
    (sameThree : names persons = names subsistences)
    (extensional : ∀ x y, names x = names y → sense x = sense y)
    : sense persons = sense subsistences := extensional _ _ sameThree

/-- ST I. 29.2, arg. 3 The composite in Boethius’s commentary. -/
theorem the_composite_can_be_referred_to_under_what_it_is_and_under_the_description_of_this_particular
    (Kind : Type)
    (essence hypostasis composite : Kind)
    (exampleOf sense : Kind → Kind)
    (instancePair : exampleOf essence = composite ∧ exampleOf hypostasis = composite)
    (ruleOfMeaning : ∀ x y, exampleOf x = exampleOf y → sense x = sense y)
    : exampleOf essence = exampleOf hypostasis ∧ sense essence = sense hypostasis := by
  have e := instancePair.1.trans instancePair.2.symm
  exact ⟨e,ruleOfMeaning _ _ e⟩

/-- ST I. 29.2, s. c. 1 The first contrary argument. -/
theorem boethiuss_attribution_of_subsistence_to_species_would_separate_it_from_person_and_hypostasis
    (Kind : Type)
    (species : Kind)
    (subsists hypostasis person : Kind → Prop)
    (boethius : subsists species)
    (universal : ¬ hypostasis species ∧ ¬ person species)
    : ¬ (∀ x, subsists x → hypostasis x) ∧ ¬ (∀ x, subsists x → person x) := ⟨fun r => universal.1 (r _ boethius),fun r => universal.2 (r _ boethius)⟩

/-- ST I. 29.2, s. c. 2 The second contrary argument. -/
theorem assigning_the_names_to_matter_and_form_would_distinguish_both_from_the_personal_whole
    (Kind : Type)
    (matter form whole : Kind)
    (hypostatic subsistence personal : Kind → Prop)
    (assignments : hypostatic matter ∧ subsistence form)
    (component : ¬ personal matter ∧ ¬ personal form)
    (subject : personal whole)
    : (¬ (∀ x, hypostatic x → personal x) ∧ ¬ (∀ x, subsistence x → personal x)) ∧ (whole ≠ matter ∧ whole ≠ form) := by
  exact ⟨⟨fun r => component.1 (r _ assignments.1),fun r => component.2 (r _ assignments.2)⟩,fun e => component.1 (e ▸ subject),fun e => component.2 (e ▸ subject)⟩

/-- ST I. 29.2, co. The two principal senses of substance. -/
theorem different_subsisting_subjects_can_answer_to_one_definition_of_what_they_are
    (Person Kind : Type)
    (first second : Person)
    (whatIs : Person → Kind)
    (commonDefinition : Kind)
    (subjects : first ≠ second)
    (humanity : whatIs first = commonDefinition ∧ whatIs second = commonDefinition)
    : (∃ a b, a ≠ b ∧ whatIs a = whatIs b) ∧ ¬ (∀ a b, whatIs a = whatIs b → a = b) := by
  have h := humanity.1.trans humanity.2.symm
  exact ⟨⟨first,second,subjects,h⟩,fun r => subjects (r _ _ h)⟩

/-- ST I. 29.2, co. Three considerations of the subject. -/
theorem one_personal_subject_can_be_described_as_subsisting_in_itself_bearing_accidents_and_instantiating_a_nature
    (Person Kind : Type)
    (socrates : Person)
    (human color : Kind)
    (hypostasis rational person subsists : Person → Prop)
    (instantiates bears : Person → Kind → Prop)
    (definition : ∀ p, person p ↔ hypostasis p ∧ rational p)
    (independent : ∀ p, hypostasis p → subsists p)
    (personal : person socrates)
    (nature : instantiates socrates human)
    (subject : bears socrates color)
    : (subsists socrates ∧ hypostasis socrates ∧ rational socrates) ∧ (∃ p, subsists p ∧ instantiates p human ∧ bears p color) := by
  have h := person_adds_rationality_to_hypostasis Person person hypostasis rational subsists definition independent socrates personal
  exact ⟨h,⟨socrates,h.1,nature,subject⟩⟩

/-- ST I. 29.2, ad 1 A customary restriction in Greek. -/
theorem a_restricted_grading_of_hypostases_by_rational_dignity_is_compatible_with_a_broader_lexical_extension
    (Kind : Type)
    (human horse : Kind)
    (hypostasis rational restricted : Kind → Prop)
    (definition : ∀ p, restricted p ↔ hypostasis p ∧ rational p)
    (subjects : hypostasis human ∧ rational human ∧ hypostasis horse ∧ ¬ rational horse)
    : restricted human ∧ (hypostasis horse ∧ ¬ restricted horse) ∧ ¬ (∀ x, hypostasis x → restricted x) := by
  have h := (definition human).mpr ⟨subjects.1,subjects.2.1⟩
  have n : ¬ restricted horse := fun r => subjects.2.2.2 ((definition horse).mp r).2
  exact ⟨h,⟨subjects.2.2.1,n⟩,fun f => n (f _ subjects.2.2.1)⟩

/-- ST I. 29.2, ad 2 Choosing a Latin translation for hypostasis. -/
theorem a_translation_can_preserve_the_plural_subjects_without_transferring_plurality_to_the_essence
    (Kind Person : Type)
    (latinSubsistences greekHypostases latinSubstance : Kind)
    (subsistent nature : Person)
    (sense : Kind → Person)
    (greek : sense greekHypostases = subsistent)
    (translation : sense latinSubsistences = sense greekHypostases)
    (essential : sense latinSubstance = nature)
    (distinction : subsistent ≠ nature)
    : sense latinSubsistences = subsistent ∧ latinSubsistences ≠ latinSubstance := by
  have h := Lombard.translating_the_plural_hypostases_preserves_the_distinction_from_ousia latinSubsistences greekHypostases latinSubstance subsistent nature sense greek translation essential distinction
  exact ⟨h.1,fun e => h.2 (congrArg sense e)⟩

/-- ST I. 29.2, ad 3 What belongs to humanity and what belongs to this human. -/
theorem common_flesh_and_bone_in_a_definition_do_not_include_this_individuals_designated_matter
    (Person Kind : Type)
    (x y : Person)
    (speciesAccount designatedMatter : Person → Kind)
    (shared : speciesAccount x = speciesAccount y)
    (material : designatedMatter x ≠ designatedMatter y)
    : x ≠ y ∧ ¬ (∀ a b, speciesAccount a = speciesAccount b → a = b) := by
  have n : x ≠ y := fun e => material (congrArg designatedMatter e)
  exact ⟨n,fun r => n (r _ _ shared)⟩

/-- ST I. 29.2, ad 4 How to read Boethius on genera and species. -/
theorem an_individuals_subsistence_under_a_species_does_not_require_a_separately_subsisting_universal
    (Kind : Type)
    (human socrates color : Kind)
    (instantiates bears : Kind → Kind → Prop)
    (subsists : Kind → Prop)
    (underSpecies : instantiates socrates human)
    (individual : subsists socrates ∧ bears socrates color)
    (noSeparate : ¬ subsists human)
    : (∃ p, instantiates p human ∧ subsists p ∧ bears p color) ∧ ¬ (∀ p s, instantiates p s → subsists p → subsists s) := ⟨⟨socrates,underSpecies,individual⟩,fun r => noSeparate (r _ _ underSpecies individual.1)⟩

/-- ST I. 29.2, ad 5 The component as principle and the composite as subject. -/
theorem one_composite_can_subsist_through_form_and_support_accidents_through_its_material_principle
    (Kind : Type)
    (whole form matter : Kind)
    (actualizes supportsThrough : Kind → Kind → Prop)
    (subsists bearer : Kind → Prop)
    (formal : actualizes form whole)
    (material : supportsThrough whole matter)
    (act : ∀ f x, actualizes f x → subsists x)
    (subjection : ∀ x m, supportsThrough x m → bearer x)
    (simpleForm : ¬ bearer form)
    : (subsists whole ∧ bearer whole) ∧ whole ≠ form ∧ ¬ (∀ f x, actualizes f x → bearer f) := by
  have h := subjection _ _ material
  exact ⟨⟨act _ _ formal,h⟩,fun e => simpleForm (e ▸ h),fun r => simpleForm (r _ _ formal)⟩

end Aquinas.Prima
