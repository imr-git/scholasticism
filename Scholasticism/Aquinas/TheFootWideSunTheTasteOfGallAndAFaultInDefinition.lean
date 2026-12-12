import Scholasticism.Aquinas.SocratesIsWhiteAndTheCompositionOfIntellectualJudgment

namespace Aquinas.Prima

/-- ST I. 85.6, arg. 1 The primary locus of falsity. -/
theorem locating_a_false_composition_in_the_mind_gives_an_instance_of_intellectual_error_without_making_bare_apprehension_false
    (Act : Type)
    (combination : Act)
    (intellectual falseAct bare : Act → Prop)
    (instanceCase : intellectual combination ∧ falseAct combination)
    (distinction : ¬ bare combination)
    : (∃ a, intellectual a ∧ falseAct a) ∧ ¬ (∀ a, intellectual a → falseAct a → bare a) := by
  exact ⟨⟨combination,instanceCase⟩,fun all => distinction (all _ instanceCase.1 instanceCase.2)⟩

/-- ST I. 85.6, arg. 2 Two kinds of fallible exercise. -/
theorem an_error_in_opinion_or_reasoning_suffices_for_a_fallible_intellectual_operation
    (Act : Type)
    (opinion inference : Act)
    (opines reasons intellectual mistaken : Act → Prop)
    (cases : opines opinion ∧ reasons inference)
    (faults : mistaken opinion ∧ mistaken inference)
    (offices : ∀ a, opines a ∨ reasons a → intellectual a)
    : (intellectual opinion ∧ mistaken opinion) ∧ (intellectual inference ∧ mistaken inference) ∧ ¬ (∀ a, intellectual a → ¬ mistaken a) := by
  have oCase := offices _ (Or.inl cases.1)
  have rCase := offices _ (Or.inr cases.2)
  exact ⟨⟨oCase,faults.1⟩,⟨rCase,faults.2⟩,fun all => all _ oCase faults.1⟩

/-- ST I. 85.6, arg. 3 Proverbs and practical error. -/
theorem an_error_in_choosing_a_supposed_good_is_an_intellectual_error_of_application_when_a_judgment_directs_the_choice
    (Course : Type)
    (choice : Course)
    (approves trulyGood judgesIntellectually : Course → Prop)
    (desire : approves choice)
    (defect : ¬ trulyGood choice)
    (application : ∀ x, approves x → judgesIntellectually x)
    : (judgesIntellectually choice ∧ approves choice ∧ ¬ trulyGood choice) ∧ ¬ (∀ x, approves x → trulyGood x) := by
  exact ⟨⟨application _ desire,desire,defect⟩,fun all => defect (all _ desire)⟩

/-- ST I. 85.6, s. c. Augustine’s qualification. -/
theorem mistaking_an_object_in_some_respect_excludes_understanding_it_in_that_respect_without_excluding_every_other_grasp
    (Respect : Type)
    (essence application : Respect)
    (mistaken understands : Respect → Prop)
    (caseOne : understands essence)
    (caseTwo : mistaken application)
    (opposition : ∀ r, mistaken r → ¬ understands r)
    : (understands essence ∧ ¬ understands application) ∧ essence ≠ application ∧ ¬ ((∃ r, mistaken r) → (∀ r, ¬ understands r)) := by
  have n := opposition _ caseTwo
  exact ⟨⟨caseOne,n⟩,fun e => n (e ▸ caseOne),fun all => all ⟨application,caseTwo⟩ _ caseOne⟩

/-- ST I. 85.6, co. Proper and incidental sensibles. -/
theorem a_common_colour_can_be_correctly_sensed_while_gall_is_mistaken_for_honey
    (Substance Colour : Type)
    (gall honey : Substance)
    (appearance : Substance → Colour)
    (isHoney : Substance → Prop)
    (similar : appearance gall = appearance honey)
    (distinctKinds : ¬ isHoney gall ∧ isHoney honey)
    : gall ≠ honey ∧ ¬ (∃ decide : Colour → Prop, ∀ x, decide (appearance x) ↔ isHoney x) := by
  refine ⟨fun e => distinctKinds.1 (e.symm ▸ distinctKinds.2),?_⟩
  rintro ⟨d,h⟩
  have k := (h honey).2 distinctKinds.2
  rw [← similar] at k
  exact distinctKinds.1 ((h gall).1 k)

/-- ST I. 85.6, co. The sun that appears a foot across. -/
theorem the_apparent_size_of_the_sun_and_the_positive_judgment_about_its_size_can_disagree
    (Body : Type)
    (sun : Body)
    (apparent measured affirmed : Body → Nat)
    (appearance : apparent sun = 1)
    (finding : 1 < measured sun)
    (belief : affirmed sun = measured sun)
    : (apparent sun ≠ measured sun ∧ affirmed sun ≠ apparent sun) ∧ ¬ (∀ x, apparent x = affirmed x) := by
  have n : apparent sun ≠ measured sun := by omega
  exact ⟨⟨n,fun e => n (e.symm.trans belief)⟩,fun all => n ((all _).trans belief)⟩

/-- ST I. 85.6, co. Immediate principles and conclusions. -/
theorem truth_preserved_through_a_valid_demonstration_depends_on_the_truth_of_its_starting_points_and_the_validity_of_its_steps
    (Claim : Type)
    (principle intermediate conclusion : Claim)
    (trueOf : Claim → Prop)
    (follows : Claim → Claim → Prop)
    (initial : trueOf principle)
    (steps : follows principle intermediate ∧ follows intermediate conclusion)
    (valid : ∀ p q, follows p q → trueOf p → trueOf q)
    : (trueOf intermediate ∧ trueOf conclusion) ∧ ¬ (follows principle intermediate ∧ follows intermediate conclusion ∧ ¬ trueOf conclusion) := by
  have m := valid _ _ steps.1 initial
  have c := valid _ _ steps.2 m
  exact ⟨⟨m,c⟩,fun h => h.2.2 c⟩

/-- ST I. 85.6, co. A definition assigned to another kind. -/
theorem a_sound_account_of_circle_can_yield_a_false_definition_when_predicated_of_triangle
    (Shape : Type)
    (circle triangle : Shape)
    (definitionOf : Shape → Shape)
    (applies : Shape → Shape → Prop)
    (different : circle ≠ triangle)
    (proper : ∀ x y, applies (definitionOf x) y → x = y)
    (successful : applies (definitionOf circle) circle)
    : (applies (definitionOf circle) circle ∧ ¬ applies (definitionOf circle) triangle) ∧ ¬ (∀ x, applies (definitionOf circle) x) := by
  have h := a_false_definition_can_arise_by_assigning_it_to_another_kind Shape circle triangle definitionOf applies different proper
  exact ⟨⟨successful,h⟩,fun all => h (all _)⟩

/-- ST I. 85.6, co. An account with incompatible parts. -/
theorem the_winged_rational_animal_conclusion_requires_a_material_incompatibility_among_its_alleged_defining_marks
    (Being : Type)
    (animal rational winged : Being → Prop)
    (incompatible : ∀ x, animal x → rational x → ¬ winged x)
    : ¬ (∃ x, animal x ∧ rational x ∧ winged x) ∧ (∀ x, animal x → winged x → ¬ rational x) := by
  constructor
  · rintro ⟨x,a,r,w⟩
    exact incompatible x a r w
  · intro x a w r
    exact incompatible x a r w

/-- ST I. 85.6, ad 1 A false combination. -/
theorem a_false_affirmation_can_lie_in_the_mind_even_if_both_terms_it_joins_have_been_correctly_grasped
    (Term : Type)
    (gall honey : Term)
    (understood : Term → Prop)
    (assertsIdentical : Term → Term → Prop)
    (terms : understood gall ∧ understood honey)
    (mistaken : assertsIdentical gall honey)
    (different : gall ≠ honey)
    : (understood gall ∧ understood honey ∧ gall ≠ honey) ∧ ¬ (∀ x y, assertsIdentical x y → x = y) := by
  exact ⟨⟨terms.1,terms.2,different⟩,fun all => different (all _ _ mistaken)⟩

/-- ST I. 85.6, ad 2 Opinion and reasoning. -/
theorem a_false_application_can_enter_a_reasoning_process_even_where_the_general_implication_is_true
    (Thing : Type)
    (item : Thing)
    (belongs hasProperty judgedMember : Thing → Prop)
    (universalLaw : ∀ x, belongs x → hasProperty x)
    (opinion : judgedMember item)
    (errorCase : ¬ belongs item ∧ ¬ hasProperty item)
    : (belongs item → hasProperty item) ∧ ¬ (∀ x, judgedMember x → belongs x) ∧ ¬ (∀ x, judgedMember x → hasProperty x) := by
  exact ⟨universalLaw _,fun all => errorCase.1 (all _ opinion),fun all => errorCase.2 (all _ opinion)⟩

/-- ST I. 85.6, ad 3 Practical application and simple grasp. -/
theorem disorder_in_the_application_to_an_appetible_object_is_compatible_with_a_correct_grasp_of_its_general_description
    (Course : Type)
    (goodCourse proposed : Course)
    (realizes takenToRealize : Course → Prop)
    (knownGood : Prop)
    (generalKnowledge : knownGood)
    (genuine : realizes goodCourse)
    (appearance : takenToRealize proposed ∧ ¬ realizes proposed)
    : knownGood ∧ goodCourse ≠ proposed ∧ ¬ (∀ x, takenToRealize x → realizes x) := by
  exact ⟨generalKnowledge,fun e => appearance.2 (e ▸ genuine),fun all => appearance.2 (all _ appearance.1)⟩

end Aquinas.Prima
