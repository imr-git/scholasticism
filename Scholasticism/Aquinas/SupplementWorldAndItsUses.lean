import Scholasticism.Aquinas.SupplementManifestAndEssentialVision

namespace Aquinas.Supplement

/-- ST Suppl. 91.1, arg. 1 Ecclesiastes on what has been. -/
theorem recurrence_of_every_possible_species_would_exclude_a_future_condition_only_if_the_newness_were_in_species
    (Kind : Type)
    (nextState : Kind)
    (past future : Kind → Prop)
    (newSpecies : ¬ past nextState)
    (recurrence : ∀ k, future k → past k)
    : ¬ future nextState := fun h => newSpecies (recurrence _ h)

/-- ST Suppl. 91.1, arg. 2 The universe and its supposed alterer. -/
theorem an_external_moving_alterer_would_be_impossible_for_the_universe_if_every_alteration_required_a_corporeal_external_cause
    (Kind : Type)
    (external mobile : Kind → Prop)
    (wholeChanges : Prop)
    (total : ∀ k, mobile k → ¬ external k)
    (demand : wholeChanges → (∃ cause, external cause ∧ mobile cause))
    : ¬ wholeChanges := fun h => (demand h).elim (fun c x => total c x.2 x.1)

/-- ST Suppl. 91.1, arg. 3 The seventh day. -/
theorem rest_from_creating_new_natures_excludes_further_perfections_only_under_the_proposed_completeness_of_initial_modes
    (Kind : Type)
    (mode : Kind)
    (initial possible : Kind → Prop)
    (absent : ¬ initial mode)
    (allModes : ∀ k, possible k → initial k)
    : ¬ possible mode := fun h => absent (allModes _ h)

/-- ST Suppl. 91.1, arg. 4 A supposed cycle of worlds. -/
theorem a_renewed_order_cannot_be_permanent_if_every_new_condition_is_contrary_to_nature_and_transient
    (Kind : Type)
    (renewed : Kind)
    (different contraryNature transient lasting : Kind → Prop)
    (change : different renewed)
    (division : ∀ k, different k → contraryNature k)
    (instability : ∀ k, contraryNature k → transient k)
    (exclusion : ∀ k, transient k → ¬ lasting k)
    : ¬ lasting renewed := exclusion _ (instability _ (division _ change))

/-- ST Suppl. 91.1, arg. 5 Merit and an insensible beneficiary. -/
theorem inanimate_nature_cannot_merit_its_own_reward_but_the_objection_needs_every_improvement_to_be_such_a_reward
    (Kind : Type)
    (earth : Kind)
    (merits newlyPerfected : Kind → Prop)
    (insensible : ¬ merits earth)
    (limitation : ∀ x, newlyPerfected x → merits x)
    : ¬ newlyPerfected earth := fun h => insensible (limitation _ h)

/-- ST Suppl. 91.1, s. c. 1 Isaiah and Revelation on a new creation. -/
theorem the_two_promises_include_a_new_condition_of_both_heaven_and_earth
    (Kind : Type)
    (heaven earth : Kind)
    (renewed : Kind → Prop)
    (sources : renewed heaven ∧ renewed earth)
    (two : heaven ≠ earth)
    : ∃ x y, x ≠ y ∧ renewed x ∧ renewed y := ⟨heaven,earth,two,sources⟩

/-- ST Suppl. 91.1, s. c. 2 Dwelling and inhabitant. -/
theorem the_fittingness_of_a_dwelling_to_its_inhabitant_connects_human_and_cosmic_renewal
    (Person Kind : Type)
    (human : Person)
    (world : Kind)
    (livesIn : Person → Kind → Prop)
    (renewed : Person → Prop)
    (shouldChange : Kind → Prop)
    (home : livesIn human world)
    (promised : renewed human)
    (proportion : ∀ p k, livesIn p k → renewed p → shouldChange k)
    : shouldChange world := proportion _ _ home promised

/-- ST Suppl. 91.1, s. c. 3 The human being as a little world. -/
theorem likeness_motivates_desire_for_the_worlds_good_under_the_microcosm_analogy
    (resembles loves desiresGood fulfilledImprovement : Prop)
    (microcosm : resembles)
    (sirach : resembles → loves)
    (love : loves → desiresGood)
    (fulfillment : desiresGood → fulfilledImprovement)
    : desiresGood ∧ fulfilledImprovement := ⟨love (sirach microcosm),fulfillment (love (sirach microcosm))⟩

/-- ST Suppl. 91.1, co. Two services and two modes of sight. -/
theorem the_loss_of_nutritive_need_and_direct_intellectual_vision_leave_a_distinct_bodily_role_for_created_signs
    (Kind : Type)
    (intellect eye : Kind)
    (seesEssence seesSign requiresSignForEssence : Kind → Prop)
    (direct : seesEssence intellect ∧ ¬ requiresSignForEssence intellect)
    (body : ¬ seesEssence eye ∧ seesSign eye)
    : intellect ≠ eye ∧ (∃ k, seesSign k ∧ ¬ seesEssence k) ∧ ¬ requiresSignForEssence intellect := ⟨fun h => body.1 (h ▸ direct.1),⟨eye,body.2,body.1⟩,direct.2⟩

/-- ST Suppl. 91.1, co. The precise meaning of renewal. -/
theorem a_world_can_acquire_a_new_degree_of_perfection_without_a_change_in_its_species
    (Kind : Type)
    (species : Kind)
    (earlier renewed : Nat)
    (increase : earlier < renewed)
    : (species,earlier) ≠ (species,renewed) ∧ (species,earlier).1 = (species,renewed).1 := ⟨fun h => Nat.ne_of_lt increase (congrArg Prod.snd h),rfl⟩

/-- ST Suppl. 91.1, ad 1 What under the sun delimits. -/
theorem a_rule_of_return_under_the_sun_is_consistent_with_an_extrinsic_gift_outside_its_scope
    (Kind : Type)
    (gift : Kind)
    (underSun recurs newGift : Kind → Prop)
    (scope : ∀ x, underSun x → recurs x)
    (beyond : newGift gift ∧ ¬ recurs gift)
    : newGift gift ∧ ¬ underSun gift := ⟨beyond.1,fun h => beyond.2 (scope _ h)⟩

/-- ST Suppl. 91.1, ad 2 Voluntary causation and a variable disposition. -/
theorem a_fixed_volition_prescribing_different_effects_at_different_times_does_not_require_a_changed_volition
    (first last : Nat)
    (prescription effect : Nat → Nat)
    (difference : prescription first ≠ prescription last)
    (enactment : ∀ t, effect t = prescription t)
    : effect first ≠ effect last := fun h => difference ((enactment first).symm.trans (h.trans (enactment last)))

/-- ST Suppl. 91.1, ad 3 Remote likeness and obedient potency. -/
theorem an_initial_capacity_to_receive_a_divine_perfection_need_not_be_initial_possession_of_it
    (Kind : Type)
    (initially later : Kind)
    (capable actual : Kind → Prop)
    (species : Kind → Nat)
    (states : capable initially ∧ ¬ actual initially ∧ actual later)
    (kind : species initially = species later)
    : species initially = species later ∧ ¬ (∀ s, capable s → actual s) ∧ initially ≠ later := ⟨kind,fun h => states.2.1 (h _ states.1),fun h => states.2.1 (h ▸ states.2.2)⟩

/-- ST Suppl. 91.1, ad 4 Above nature and lasting. -/
theorem a_supernatural_condition_conserved_by_a_permanent_agent_need_not_be_either_intrinsic_or_violent
    (sustains holds : Nat → Prop)
    (intrinsic contrary : Prop)
    (status : ¬ intrinsic ∧ ¬ contrary)
    (agent : ∀ n, sustains n)
    (conservation : ∀ n, sustains n → holds n)
    : (∀ n, holds n) ∧ ¬ intrinsic ∧ ¬ contrary := ⟨fun n => conservation n (agent n),status⟩

/-- ST Suppl. 91.1, ad 5 Who merits the adornment?. -/
theorem improvement_of_a_garment_on_account_of_its_wearer_refutes_a_universal_self_merit_condition
    (Kind : Type)
    (wearer garment : Kind)
    (merits improved : Kind → Prop)
    (forWhom : Kind → Kind → Prop)
    (wearerCase : merits wearer ∧ forWhom garment wearer)
    (physical : improved garment ∧ ¬ merits garment)
    : wearer ≠ garment ∧ ¬ (∀ k, improved k → merits k) := ⟨fun h => physical.2 (h ▸ wearerCase.1),fun h => physical.2 (h _ physical.1)⟩

end Aquinas.Supplement
