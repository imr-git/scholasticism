import Scholasticism.Aquinas.ExemplarsAndTheOrderOfAWhole

namespace Aquinas.Prima

/-- ST I. 15.3, arg. 1 The first limit on the general claim. -/
theorem a_known_evil_is_a_counterexample_to_a_positive_exemplar_for_everything_known
    (Kind : Type)
    (fault : Kind)
    (known positiveModel : Kind → Prop)
    (knowledge : known fault)
    (privation : ¬ positiveModel fault)
    : ¬ (∀ x, known x → positiveModel x) := fun rule => privation (rule _ knowledge)

/-- ST I. 15.3, arg. 2 Dionysius on determining and effective wills. -/
theorem a_never_realized_possible_cannot_have_an_effective_exemplar_if_every_such_exemplar_issues_in_a_work
    (Person Kind : Type)
    (alternative : Person)
    (known productiveModel : Person → Prop)
    (madeAt : Person → Kind → Prop)
    (knowledge : known alternative)
    (absent : ∀ t, ¬ madeAt alternative t)
    (effect : ∀ x, productiveModel x → (∃ t, madeAt x t))
    : known alternative ∧ ¬ productiveModel alternative := ⟨knowledge,fun h => by obtain ⟨t,made⟩ := effect _ h; exact absent t made⟩

/-- ST I. 15.3, arg. 3 What could be a form of prime matter?. -/
theorem the_objection_about_prime_matter_requires_a_proper_form_of_its_own_for_every_exemplified_object
    (Kind : Type)
    (matter : Kind)
    (known hasOwnForm hasSeparateIdea : Kind → Prop)
    (material : known matter ∧ ¬ hasOwnForm matter)
    (rule : ∀ x, hasSeparateIdea x → hasOwnForm x)
    : known matter ∧ ¬ hasSeparateIdea matter := ⟨material.1,fun h => material.2 (rule _ h)⟩

/-- ST I. 15.3, arg. 4 What the reported Platonic account excludes. -/
theorem excluding_even_one_known_kind_from_ideas_defeats_an_unqualified_generalization
    (Kind : Type)
    (individual genus accidentKind : Kind)
    (known hasSeparateIdea : Kind → Prop)
    (objects : known individual ∧ known genus ∧ known accidentKind)
    (restriction : ¬ hasSeparateIdea individual)
    : ¬ (∀ x, known x → hasSeparateIdea x) := fun h => restriction (h _ objects.1)

/-- ST I. 15.3, s. c. An argument using Augustine’s definition. -/
theorem a_proper_account_in_the_divine_mind_supplies_an_idea_in_the_cognitive_sense
    (Person Kind : Type)
    (known : Person → Prop)
    (properAccount cognitiveIdea : Kind → Person → Prop)
    (accounts : ∀ x, known x → (∃ f, properAccount f x))
    (definition : ∀ f x, properAccount f x → cognitiveIdea f x)
    : ∀ x, known x → (∃ f, cognitiveIdea f x) := fun x h => by obtain ⟨f,ground⟩ := accounts _ h; exact ⟨f,definition _ _ ground⟩

/-- ST I. 15.3, co. A model for making and an account for knowing. -/
theorem an_actual_work_and_a_never_realized_intelligible_have_different_exemplary_status
    (Person Kind : Type)
    (work alternative : Person)
    (instant : Kind)
    (madeAt : Person → Kind → Prop)
    (intelligible hasAccount hasExemplar : Person → Prop)
    (production : ∀ x, hasExemplar x → (∃ t, madeAt x t))
    (design : ∀ x t, madeAt x t → hasExemplar x)
    (knowledge : ∀ x, intelligible x → hasAccount x)
    (actual : madeAt work instant)
    (possible : intelligible alternative ∧ (∀ t, ¬ madeAt alternative t))
    : hasExemplar work ∧ hasAccount alternative ∧ ¬ hasExemplar alternative := by
  obtain ⟨made,unmade⟩ := cognitive_idea_extends_beyond_production Person Kind madeAt intelligible hasAccount hasExemplar production design knowledge
  exact ⟨made _ _ actual,unmade _ possible.1 possible.2⟩

/-- ST I. 15.3, ad 1 Evil and the account of the due good. -/
theorem a_privation_can_be_known_through_its_good_without_an_exemplar_or_positive_account_of_its_own
    (Person Kind : Type)
    (fault : Person)
    (good : Kind)
    (privationOf knownThrough : Person → Kind → Prop)
    (ownPositiveAccount produced hasExemplar : Person → Prop)
    (loss : privationOf fault good)
    (access : ∀ x g, privationOf x g → knownThrough x g)
    (privative : ¬ ownPositiveAccount fault ∧ ¬ produced fault)
    (design : ∀ x, hasExemplar x → produced x)
    : knownThrough fault good ∧ ¬ ownPositiveAccount fault ∧ ¬ hasExemplar fault := ⟨access _ _ loss,privative.1,fun h => privative.2 (design _ h)⟩

/-- ST I. 15.3, ad 2 The scope of virtual practical knowledge. -/
theorem an_unmade_possibility_is_known_under_its_own_account_while_remaining_only_virtually_practical
    (Kind : Type)
    (alternative : Kind)
    (producible produced practicalAsToEnd purelySpeculative hasAccount : Kind → Prop)
    (restriction : ∀ x, practicalAsToEnd x ↔ produced x)
    (beyond : ∀ x, ¬ producible x → purelySpeculative x)
    (effect : ∀ x, produced x → producible x)
    (possibility : producible alternative ∧ ¬ produced alternative)
    (intelligibility : ∀ x, producible x → hasAccount x)
    : hasAccount alternative ∧ ¬ practicalAsToEnd alternative := ⟨intelligibility _ possibility.1,(practical_knowledge_depends_on_a_productive_end Kind producible produced practicalAsToEnd purelySpeculative restriction beyond effect).1 _ possibility.1 possibility.2⟩

/-- ST I. 15.3, ad 3 Matter with a form. -/
theorem the_idea_of_the_composite_includes_its_matter_without_a_second_pattern_for_bare_matter
    (Person Kind : Type)
    (matter compound : Person)
    (exemplar : Kind)
    (plannedBy : Person → Kind → Prop)
    (constituent : Person → Person → Prop)
    (separatelyProduced : Person → Prop)
    (composite : plannedBy compound exemplar)
    (component : constituent matter compound)
    (design : ∀ x w f, constituent x w → plannedBy w f → plannedBy x f)
    (origin : ¬ separatelyProduced matter)
    : plannedBy matter exemplar ∧ ¬ separatelyProduced matter := ⟨design _ _ _ component composite,origin⟩

/-- ST I. 15.3, ad 4 Kinds and concomitant features. -/
theorem a_genus_and_an_inseparable_feature_are_reached_through_the_plan_for_the_concrete_species_or_subject
    (Person Kind : Type)
    (genus species feature subject : Person)
    (model : Person → Kind)
    (producedOnlyWith : Person → Person → Prop)
    (dependence : producedOnlyWith genus species ∧ producedOnlyWith feature subject)
    (sharedPlan : ∀ x y, producedOnlyWith x y → model x = model y)
    : model genus = model species ∧ model feature = model subject := ⟨sharedPlan _ _ dependence.1,sharedPlan _ _ dependence.2⟩

/-- ST I. 15.3, ad 4 The house and its later decoration. -/
theorem a_later_painting_can_require_a_new_design_distinct_from_the_plan_of_the_completed_house
    (Person Kind : Type)
    (house painting : Person)
    (design : Person → Kind)
    (plannedAtConstruction : Kind → Prop)
    (first : plannedAtConstruction (design house))
    (later : ¬ plannedAtConstruction (design painting))
    : design painting ≠ design house := fun h => later (h ▸ first)

/-- ST I. 15.3, ad 4 The singular as an intended effect. -/
theorem divine_providence_reaches_a_particular_as_such_beyond_the_preservation_of_its_species
    (Person : Type)
    (individual : Person)
    (singular providedFor intendedAsThis : Person → Prop)
    (caseIndividual : singular individual)
    (providence : ∀ x, singular x → providedFor x)
    (intention : ∀ x, singular x → providedFor x → intendedAsThis x)
    : providedFor individual ∧ intendedAsThis individual := ⟨providence _ caseIndividual,intention _ caseIndividual (providence _ caseIndividual)⟩

end Aquinas.Prima
