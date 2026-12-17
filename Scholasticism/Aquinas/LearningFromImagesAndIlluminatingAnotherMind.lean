import Scholasticism.Aquinas.EssencePowerAndTheActProperToEach

namespace Aquinas.Prima

/-- ST I. 54.4, arg. 1 What becomes and what makes. -/
theorem the_analogy_of_matter_and_maker_in_every_nature_requires_a_domain_containing_the_angel
    (Kind : Type)
    (angel : Kind)
    (nature inDomain receptive productive : Kind → Prop)
    (natural : nature angel)
    (range : ∀ x, nature x → inDomain x)
    (analogy : ∀ x, inDomain x → receptive x ∧ productive x)
    : (receptive angel ∧ productive angel) ∧ (∀ x, nature x → productive x) := by
  exact ⟨analogy _ (range _ natural),fun x h => (analogy _ (range _ h)).2⟩

/-- ST I. 54.4, arg. 2 Between two spirits in a hierarchy. -/
theorem an_intermediate_illuminator_is_both_receiver_and_giver_but_the_two_intellect_titles_require_converse_rules
    (Kind : Type)
    (higher middle lower : Kind)
    (illuminates : Kind → Kind → Prop)
    (agent possible : Kind → Prop)
    (hierarchy : illuminates higher middle ∧ illuminates middle lower)
    (giving : ∀ x y, illuminates x y → agent x)
    (receiving : ∀ x y, illuminates x y → possible y)
    : (possible middle ∧ agent middle) ∧ (∃ x y, illuminates x middle ∧ illuminates middle y) := by
  exact ⟨⟨receiving _ _ hierarchy.1,giving _ _ hierarchy.2⟩,higher,lower,hierarchy⟩

/-- ST I. 54.4, s. c. Colours, sight and illumination. -/
theorem the_two_intellectual_relations_to_a_phantasm_are_unavailable_in_a_subject_that_does_not_know_through_phantasms
    (Person Kind : Type)
    (angel : Person)
    (image : Kind → Prop)
    (uses : Person → Kind → Prop)
    (agent possible : Person → Prop)
    (abstraction : ∀ x, agent x → (∃ f, image f ∧ uses x f))
    (reception : ∀ x, possible x → (∃ f, image f ∧ uses x f))
    (separate : ∀ f, image f → ¬ uses angel f)
    : ¬ agent angel ∧ ¬ possible angel := by
  have n : ¬ ∃ f, image f ∧ uses angel f := by
    rintro ⟨f,i,h⟩
    exact separate _ i h
  exact ⟨fun h => n (abstraction _ h),fun h => n (reception _ h)⟩

/-- ST I. 54.4, co. Three stages of a learner. -/
theorem a_learner_can_acquire_a_science_before_actually_considering_what_has_been_learned
    (Kind : Type)
    (before learned attending : Kind)
    (possesses considers : Kind → Prop)
    (prior : ¬ possesses before)
    (habit : possesses learned ∧ ¬ considers learned)
    (attention : considers attending)
    (exercise : ∀ t, considers t → possesses t)
    : (before ≠ learned ∧ learned ≠ attending ∧ before ≠ attending) ∧ ¬ (∀ t, possesses t → considers t) := by
  exact ⟨⟨fun e => prior (e ▸ habit.1),fun e => habit.2 (e ▸ attention),fun e => prior (e ▸ exercise _ attention)⟩,fun all => habit.2 (all _ habit.1)⟩

/-- ST I. 54.4, co. Two different necessities in human knowing. -/
theorem a_natural_angelic_object_already_intelligible_and_a_naturally_possessed_form_remove_two_distinct_needs
    (Kind : Type)
    (angel human : Kind)
    (abstraction reception potentialObjects lacksForms : Kind → Prop)
    (active : ∀ x, abstraction x → potentialObjects x)
    (passive : ∀ x, reception x → lacksForms x)
    (angelic : ¬ potentialObjects angel ∧ ¬ lacksForms angel)
    (learning : abstraction human ∧ reception human)
    : (¬ abstraction angel ∧ ¬ reception angel) ∧ (potentialObjects human ∧ lacksForms human) ∧ angel ≠ human := by
  have n := the_human_distinction_of_agent_and_possible_intellect Kind angel abstraction reception potentialObjects lacksForms active passive angelic
  exact ⟨n,⟨active _ learning.1,passive _ learning.2⟩,fun e => n.1 (e ▸ learning.1)⟩

/-- ST I. 54.4, ad 1 The restriction to what comes to be. -/
theorem an_actually_possessed_natural_knowledge_has_no_prior_stage_of_its_absence_from_the_knower
    (Kind : Type)
    (existsAt possesses : Kind → Prop)
    (natural : ∀ t, existsAt t → possesses t)
    : ¬ (∃ s t, existsAt s ∧ existsAt t ∧ ¬ possesses s ∧ possesses t) := by
  rintro ⟨s,_,first,_,lack,_⟩
  exact lack (natural _ first)

/-- ST I. 54.4, ad 2 The person illuminated and the object abstracted. -/
theorem communicating_an_already_intelligible_teaching_to_another_mind_does_not_make_the_teaching_newly_intelligible_in_itself
    (Person Kind : Type)
    (higher lower : Person)
    (teaching : Kind)
    (distinguishes canUnderstand : Person → Kind → Prop)
    (adaptedTo receives : Kind → Person → Prop)
    (alreadyIntelligible merelyPotential : Kind → Prop)
    (analysis : distinguishes higher teaching)
    (adaptation : ∀ f, distinguishes higher f → adaptedTo f lower)
    (offered : receives teaching lower)
    (learning : ∀ f x, adaptedTo f x → receives f x → canUnderstand x f)
    (actuality : alreadyIntelligible teaching)
    (exclusion : ∀ f, alreadyIntelligible f → ¬ merelyPotential f)
    : (canUnderstand lower teaching ∧ ¬ merelyPotential teaching) ∧ ¬ (∀ f, canUnderstand lower f → merelyPotential f) := by
  have k := illumination_adapts_a_universal_truth_to_a_lesser_recipient Person Kind higher lower teaching distinguishes adaptedTo receives canUnderstand analysis adaptation offered learning
  have n := exclusion _ actuality
  exact ⟨⟨k,n⟩,fun all => n (all _ k)⟩

/-- ST I. 54.4, ad 2 The mystery received from above. -/
theorem reception_of_a_revealed_mystery_does_not_supply_an_example_of_acquiring_a_naturally_knowable_form
    (Person Kind : Type)
    (angel : Person)
    (mystery : Kind)
    (naturallyKnown disclosed knownByGrace acquiredNaturally : Person → Kind → Prop)
    (hidden : ¬ naturallyKnown angel mystery)
    (revelation : disclosed angel mystery)
    (reception : ∀ a f, disclosed a f → knownByGrace a f)
    (scope : ∀ a f, acquiredNaturally a f → naturallyKnown a f)
    : (knownByGrace angel mystery ∧ ¬ acquiredNaturally angel mystery) ∧ ¬ (∀ f, disclosed angel f → acquiredNaturally angel f) := by
  have g := graced_disclosure_of_hidden_mysteries Person Kind angel mystery naturallyKnown disclosed knownByGrace hidden revelation reception
  have n := fun h => g.2 (scope _ _ h)
  exact ⟨⟨g.1,n⟩,fun all => n (all _ revelation)⟩

end Aquinas.Prima
