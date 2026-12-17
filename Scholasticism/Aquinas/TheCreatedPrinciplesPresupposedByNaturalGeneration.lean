import Scholasticism.Aquinas.SignsOfAnOriginAndTheLimitsOfATrace

namespace Aquinas.Prima

/-- ST I. 45.8, arg. 1 Material constitution and material presupposition. -/
theorem having_no_matter_as_a_part_is_consistent_with_inhering_in_existing_matter
    (Kind Person : Type)
    (form : Kind)
    (body : Person)
    (materialPart subjectFor : Person → Kind → Prop)
    (immaterialAsPrinciple : ∀ p, ¬ materialPart p form)
    (reception : subjectFor body form)
    : ((∀ p, ¬ materialPart p form) ∧ (∃ p, subjectFor p form)) ∧ ¬ (∀ f, (∀ p, ¬ materialPart p f) → (∀ p, ¬ subjectFor p f)) := ⟨⟨immaterialAsPrinciple,⟨body,reception⟩⟩,fun rule => rule form immaterialAsPrinciple body reception⟩

/-- ST I. 45.8, arg. 2 Does a quality suffice for substantial generation. -/
theorem excluding_a_substantial_effect_from_accidental_agency_requires_the_assumption_that_the_quality_acts_by_itself
    (Kind : Type)
    (generation : Kind)
    (natural byQualityAlone substantial separateCreation : Kind → Prop)
    (caseData : substantial generation)
    (restriction : ∀ x, natural x → byQualityAlone x)
    (proportion : ∀ x, byQualityAlone x → ¬ substantial x)
    (options : natural generation ∨ separateCreation generation)
    : ¬ natural generation ∧ separateCreation generation := by
  have no := fun n => proportion _ (restriction _ n) caseData
  exact ⟨no,options.elim (fun n => (no n).elim) id⟩

/-- ST I. 45.8, arg. 3 The putrefaction example in the objection. -/
theorem the_absence_of_a_same_kind_parent_would_force_separate_creation_only_if_all_natural_generation_were_univocal
    (Kind : Type)
    (caseOfDecay : Kind)
    (natural univocal createdSeparately : Kind → Prop)
    (allegation : ¬ univocal caseOfDecay)
    (rule : ∀ e, natural e → univocal e)
    (alternatives : natural caseOfDecay ∨ createdSeparately caseOfDecay)
    : ¬ natural caseOfDecay ∧ createdSeparately caseOfDecay := by
  have no := fun h => allegation (rule _ h)
  exact ⟨no,alternatives.elim (fun h => (no h).elim) id⟩

/-- ST I. 45.8, arg. 4 The scope of creature. -/
theorem making_a_natural_product_uncreated_requires_that_creation_be_a_fresh_operation_in_every_natural_generation
    (Kind : Type)
    (product : Kind)
    (creature newCreation : Kind → Prop)
    (createdOrder : creature product)
    (generation : ¬ newCreation product)
    : (creature product ∧ ¬ newCreation product) ∧ ¬ (∀ x, creature x → newCreation x) := ⟨⟨createdOrder,generation⟩,fun law => generation (law _ createdOrder)⟩

/-- ST I. 45.8, s. c. Augustine on the first institution and the growth of a tree. -/
theorem the_trees_visible_growth_can_follow_from_a_seed_without_the_tree_having_been_present_in_its_full_size
    (Kind : Type)
    (seed matureTree : Kind)
    (hasTreeCapacity hasMatureForm : Kind → Prop)
    (seedData : hasTreeCapacity seed ∧ ¬ hasMatureForm seed)
    (visible : hasMatureForm matureTree)
    : (hasTreeCapacity seed ∧ seed ≠ matureTree) ∧ ¬ (∀ x, hasTreeCapacity x → hasMatureForm x) := ⟨⟨seedData.1,fun eq => seedData.2 (eq ▸ visible)⟩,fun law => seedData.2 (law _ seedData.1)⟩

/-- ST I. 45.8, co. The hypothesis that forms are already hidden in matter. -/
theorem the_prior_potentiality_of_a_form_is_compatible_with_its_first_actuality_at_generation
    (Kind Person : Type)
    (previous subsequent : Kind)
    (material : Kind → Person)
    (canTakeForm actualForm : Kind → Prop)
    (sameMatter : material previous = material subsequent)
    (initial : canTakeForm previous ∧ ¬ actualForm previous)
    (outcome : actualForm subsequent)
    : (material previous = material subsequent ∧ previous ≠ subsequent) ∧ ¬ (∀ s, canTakeForm s → actualForm s) := ⟨⟨sameMatter,fun eq => initial.2 (eq ▸ outcome)⟩,fun law => initial.2 (law _ initial.1)⟩

/-- ST I. 45.8, co. The hypothesis that a separated agent gives each form. -/
theorem a_generated_composite_can_be_naturally_produced_without_an_independent_creation_of_its_inherent_form
    (Kind : Type)
    (whole form : Kind)
    (subsists independentlyCreated inherent producedByNature becomesActual : Kind → Prop)
    (generation : producedByNature whole ∧ becomesActual form)
    (dependence : inherent form)
    (subjectRule : ∀ x, independentlyCreated x → subsists x)
    (formRule : ∀ x, inherent x → ¬ subsists x)
    : (producedByNature whole ∧ becomesActual form ∧ ¬ independentlyCreated form) ∧ ¬ (∀ x, becomesActual x → independentlyCreated x) := by
  have no := what_is_created_properly_and_what_is_concreated Kind subsists independentlyCreated inherent subjectRule formRule form dependence
  exact ⟨⟨generation.1,generation.2,no⟩,fun law => no (law _ generation.2)⟩

/-- ST I. 45.8, ad 1 Beginning in act by concomitance. -/
theorem a_forms_actual_beginning_can_coincide_with_a_composites_production_without_an_independent_production_of_the_form
    (Kind : Type)
    (composite form : Kind)
    (beginning : Kind → Nat)
    (madeInOwnRight : Kind → Prop)
    (simultaneous : beginning form = beginning composite)
    (contrast : madeInOwnRight composite ∧ ¬ madeInOwnRight form)
    : (beginning form = beginning composite ∧ madeInOwnRight composite) ∧ ¬ (∀ x y, beginning x = beginning y → madeInOwnRight y → madeInOwnRight x) := ⟨⟨simultaneous,contrast.1⟩,fun rule => contrast.2 (rule _ _ simultaneous contrast.1)⟩

/-- ST I. 45.8, ad 2 The operative quality acts through the substantial form. -/
theorem the_active_quality_can_be_a_means_by_which_a_substance_produces_a_like_substance
    (Kind Person : Type)
    (generator offspring : Person)
    (quality : Kind)
    (usesQuality : Person → Kind → Prop)
    (sameKind : Person → Person → Prop)
    (sufficientByItself : Kind → Prop)
    (means : usesQuality generator quality)
    (substantial : sameKind generator offspring)
    (dependence : ¬ sufficientByItself quality)
    : (usesQuality generator quality ∧ sameKind generator offspring) ∧ ¬ (∀ a q, usesQuality a q → sufficientByItself q) := ⟨⟨means,substantial⟩,fun inference => dependence (inference _ _ means)⟩

/-- ST I. 45.8, ad 3 Universal and particular causes in Aquinas’s biological example. -/
theorem allowing_an_analogous_agent_for_one_class_does_not_remove_the_same_kind_generator_required_in_the_other
    (Kind : Type)
    (lower higher : Kind)
    (natural universalSuffices requiresSameKind separatelyCreated : Kind → Prop)
    (firstCase : natural lower ∧ universalSuffices lower)
    (secondCase : natural higher ∧ requiresSameKind higher)
    (particular : ∀ x, requiresSameKind x → ¬ universalSuffices x)
    (exclusion : ∀ x, natural x → ¬ separatelyCreated x)
    : (universalSuffices lower ∧ ¬ universalSuffices higher) ∧ (¬ separatelyCreated lower ∧ ¬ separatelyCreated higher) := ⟨⟨firstCase.2,particular _ secondCase.2⟩,exclusion _ firstCase.1,exclusion _ secondCase.1⟩

/-- ST I. 45.8, ad 3 What a later controlled comparison establishes. -/
theorem decay_in_a_closed_vessel_without_larvae_refutes_the_sufficiency_of_decay_alone_in_redis_comparison
    (Kind : Type)
    (accessible closedVessel : Kind)
    (decays admitsFlies hasLarvae : Kind → Prop)
    (openCase : decays accessible ∧ admitsFlies accessible ∧ hasLarvae accessible)
    (closedCase : decays closedVessel ∧ ¬ admitsFlies closedVessel ∧ ¬ hasLarvae closedVessel)
    : (∃ x, decays x ∧ admitsFlies x ∧ hasLarvae x) ∧ ¬ (∀ x, decays x → hasLarvae x) := ⟨⟨accessible,openCase⟩,fun rule => closedCase.2.2 (rule _ closedCase.1)⟩

/-- ST I. 45.8, ad 4 Why a natural product is called a creature. -/
theorem a_naturally_generated_product_can_be_a_creature_by_dependence_on_a_created_material_principle
    (Kind Person : Type)
    (generation : Kind)
    (natural creation productIsCreature : Kind → Prop)
    (changes uses : Kind → Person → Prop)
    (originallyCreated : Person → Prop)
    (process : natural generation)
    (naturalMaterial : ∀ x, natural x → (∃ m, changes x m))
    (change : ∀ x m, changes x m → uses x m)
    (scope : ∀ x m, creation x → ¬ uses x m)
    (createdPrinciples : ∀ x m, natural x → uses x m → originallyCreated m)
    (derivative : ∀ x m, uses x m → originallyCreated m → productIsCreature x)
    : (productIsCreature generation ∧ ¬ creation generation) ∧ (∃ m, uses generation m ∧ originallyCreated m) := by
  obtain ⟨m,moved⟩ := naturalMaterial _ process
  have used := change _ _ moved
  have source := createdPrinciples _ _ process used
  have no := natural_generation_presupposes_created_material Kind Person natural creation changes uses naturalMaterial change scope _ process
  exact ⟨⟨derivative _ _ used source,no⟩,⟨m,used,source⟩⟩

end Aquinas.Prima
