import Scholasticism.Aquinas.TheEndOfEachPartAndTheGoodOfTheCreatedWhole

namespace Aquinas.Prima

/-- ST I. 65.3, arg. 1 Does wisdom use the same intermediary twice?. -/
theorem the_order_of_governance_would_imply_a_created_mediator_of_production_only_if_the_same_intermediaries_belong_to_both_orders
    (Person Kind : Type)
    (angel : Person)
    (body : Kind)
    (governs produces : Person → Kind → Prop)
    (wiseRule wiseProduction : Kind → Prop)
    (psalm : wiseProduction body)
    (government : wiseRule body ∧ governs angel body)
    (transfer : ∀ a x, wiseRule x → wiseProduction x → governs a x → produces a x)
    : produces angel body ∧ (¬ produces angel body → ¬ (∀ a x, governs a x → produces a x)) := by
  exact ⟨transfer _ _ government.1 psalm government.2,fun n all => n (all _ _ government.2)⟩

/-- ST I. 65.3, arg. 2 The distance of the corruptible. -/
theorem unequal_perfections_force_distinct_immediate_causes_under_the_additional_premise_that_one_cause_must_always_have_one_kind_of_effect
    (Person Kind : Type)
    (body spirit : Kind)
    (source : Kind → Person)
    (grade : Kind → Nat)
    (unequal : grade body < grade spirit)
    (uniform : ∀ x y, source x = source y → grade x = grade y)
    : source body ≠ source spirit ∧ body ≠ spirit := by
  have n := Nat.ne_of_lt unequal
  exact ⟨fun e => n (uniform _ _ e),fun e => n (congrArg grade e)⟩

/-- ST I. 65.3, arg. 3 From finite size to actual production. -/
theorem the_step_from_a_finite_effect_to_its_actual_production_by_a_spirit_needs_both_a_power_measure_and_a_principle_of_actualization
    (Person Kind : Type)
    (spirit : Person)
    (body : Kind)
    (finite : Kind → Prop)
    (fitPowers : Person → Prop)
    (canMake made : Person → Kind → Prop)
    (bounded : finite body)
    (rank : fitPowers spirit)
    (proportional : ∀ a x, fitPowers a → finite x → canMake a x)
    : canMake spirit body ∧ ((∀ a x, canMake a x → made a x) → made spirit body) ∧ (¬ made spirit body → ¬ (∀ a x, canMake a x → made a x)) := by
  have c := proportional _ _ rank bounded
  exact ⟨c,fun all => all _ _ c,fun n all => n (all _ _ c)⟩

/-- ST I. 65.3, s. c. The scope of heaven and earth. -/
theorem the_heaven_and_earth_of_genesis_include_the_first_bodily_subject_under_the_reading_that_creation_is_ascribed_to_god_immediately
    (Person Kind : Type)
    (god : Person)
    (matter : Kind)
    (withinPair : Kind → Prop)
    (createdInGenesis immediatelyMakes : Person → Kind → Prop)
    (cosmos : withinPair matter)
    (genesis : ∀ x, withinPair x → createdInGenesis god x)
    (forceOfCreates : ∀ a x, createdInGenesis a x → immediatelyMakes a x)
    : createdInGenesis god matter ∧ immediatelyMakes god matter := by
  have h := genesis _ cosmos
  exact ⟨h,forceOfCreates _ _ h⟩

/-- ST I. 65.3, co. Three extensions in the causal argument. -/
theorem being_extends_beyond_life_and_life_beyond_intelligence_given_a_living_nonintellectual_and_an_inanimate_instance
    (Kind : Type)
    (plant stone : Kind)
    (existsInNature living understands : Kind → Prop)
    (intellectual : ∀ x, understands x → living x)
    (vital : ∀ x, living x → existsInNature x)
    (vegetable : living plant ∧ ¬ understands plant)
    (mineral : existsInNature stone ∧ ¬ living stone)
    : (∀ x, understands x → existsInNature x) ∧ ¬ (∀ x, living x → understands x) ∧ ¬ (∀ x, existsInNature x → living x) ∧ plant ≠ stone := by
  exact ⟨fun x h => vital _ (intellectual _ h),fun h => vegetable.2 (h _ vegetable.1),fun h => mineral.2 (h _ mineral.1),fun e => mineral.2 (e ▸ vegetable.1)⟩

/-- ST I. 65.3, co. The first bodily subject. -/
theorem a_secondary_cause_needing_a_preexisting_subject_cannot_be_the_immediate_creator_of_a_bodys_entire_substance
    (Person Kind : Type)
    (god : Person)
    (body : Kind)
    (creates : Person → Kind → Prop)
    (uses : Person → Kind → Kind → Prop)
    (production : ∃ a, creates a body)
    (secondary : ∀ a x, a ≠ god → creates a x → (∃ s, uses a x s))
    (entire : ∀ a x s, creates a x → ¬ uses a x s)
    : creates god body ∧ (∀ a, creates a body → a = god) := by
  have unique : ∀ a x, creates a x → a = god := by
    intro a x c
    apply Classical.byContradiction
    intro n
    obtain ⟨s,w⟩ := secondary _ _ n c
    exact entire _ _ _ c w
  have g := a_creator_of_matter_must_be_the_first_cause Person Kind god body creates creates (fun _ _ h => h) unique production
  exact ⟨g,fun a h => unique a body h⟩

/-- ST I. 65.3, co. Which link fails in a descending series?. -/
theorem an_instrument_that_disposes_a_subject_cannot_supply_the_first_subject_by_that_very_instrumental_action
    (Person Kind : Type)
    (angel : Person)
    (instrumental creates : Person → Prop)
    (disposes uses : Person → Kind → Prop)
    (firstLink : instrumental angel)
    (proper : ∀ a, instrumental a → (∃ op, disposes a op))
    (needs : ∀ a op, disposes a op → (∃ m, uses a m))
    (total : ∀ a m, creates a → ¬ uses a m)
    : (∃ m, uses angel m) ∧ ¬ creates angel := by
  have p := a_dispositive_instrument_needs_a_subject_for_its_proper_operation instrumental disposes uses proper needs angel firstLink
  obtain ⟨m,w⟩ := p
  exact ⟨⟨m,w⟩,fun c => total _ _ c w⟩

/-- ST I. 65.3, ad 1 Order in the effects. -/
theorem wisdom_can_institute_unequal_created_grades_without_assigning_one_creature_as_anothers_creator
    (Kind : Type)
    (god higher lower : Kind)
    (grade : Kind → Nat)
    (firstSource : Kind → Kind)
    (ranks : grade lower < grade higher)
    (origins : firstSource higher = god ∧ firstSource lower = god)
    (creature : god ≠ higher)
    : (firstSource lower = firstSource higher ∧ grade lower < grade higher) ∧ ¬ (∀ x y, grade x < grade y → firstSource x = y) := by
  exact ⟨⟨origins.2.trans origins.1.symm,ranks⟩,fun all => creature (origins.2.symm.trans (all _ _ ranks))⟩

/-- ST I. 65.3, ad 2 One wise agent and different works. -/
theorem one_artisan_conceiving_two_different_patterns_can_produce_works_of_different_kinds_by_the_one_art
    (Person Kind : Type)
    (artisan : Person)
    (left right : Kind)
    (maker : Kind → Person)
    (pattern finishedForm : Kind → Kind)
    (agency : maker left = artisan ∧ maker right = artisan)
    (designs : pattern left ≠ pattern right)
    (execution : ∀ x, maker x = artisan → finishedForm x = pattern x)
    : (maker left = maker right ∧ finishedForm left ≠ finishedForm right) ∧ ¬ (∀ x y, maker x = maker y → finishedForm x = finishedForm y) := by
  have m := agency.1.trans agency.2.symm
  have d : finishedForm left ≠ finishedForm right := fun eq => designs ((execution _ agency.1).symm.trans (eq.trans (execution _ agency.2)))
  exact ⟨⟨m,d⟩,fun all => d (all _ _ m)⟩

/-- ST I. 65.3, ad 3 Power measured by the mode of production. -/
theorem a_finite_effect_can_exceed_every_created_agents_power_when_the_mode_of_production_excludes_any_existing_capacity
    (Person Kind : Type)
    (creator : Person)
    (body : Kind)
    (creature finitePower creates produces : Person → Prop)
    (usesCapacity : Person → Kind → Prop)
    (finiteEffect : Kind → Prop)
    (size : finiteEffect body)
    (origin : creates creator)
    (bounded : ∀ a, creature a → finitePower a)
    (natural : ∀ a, finitePower a → produces a → (∃ p, usesCapacity a p))
    (active : ∀ a, creates a → produces a)
    (entire : ∀ a p, creates a → ¬ usesCapacity a p)
    : (finiteEffect body ∧ ¬ finitePower creator) ∧ ¬ creature creator := by
  have h := an_agent_whose_finite_power_presupposes_some_passive_capacity_cannot_create_without_a_subject Kind Person creature finitePower creates produces usesCapacity bounded natural active entire
  exact ⟨⟨size,h.1 _ origin⟩,fun c => h.2 _ c origin⟩

end Aquinas.Prima
