import Scholasticism.Aquinas.CreationByMinistry
import Scholasticism.Lombard.AngelicCreation
import Scholasticism.Aquinas.WhatIsCreatedAndThatByWhichItExists

namespace Aquinas.Prima

/-- ST I. 45.5, arg. 1 Reproducing a likeness. -/
theorem the_transfer_from_generation_to_a_separate_substance_requires_a_new_premise_about_the_kind_of_likeness_produced
    (Person : Type)
    (higher : Person)
    (producesLike originatesImmaterial creates : Person → Prop)
    (transfer : producesLike higher)
    (strongReading : ∀ x, producesLike x → originatesImmaterial x)
    (immaterial : ∀ x, originatesImmaterial x → creates x)
    : (originatesImmaterial higher ∧ creates higher) ∧ ((¬ creates higher) → ¬ (∀ x, producesLike x → originatesImmaterial x)) := by
  have origin := strongReading _ transfer
  exact ⟨⟨origin,immaterial _ origin⟩,fun no universal => no (immaterial _ (universal _ transfer))⟩

/-- ST I. 45.5, arg. 2 Is nothing easier to overcome. -/
theorem ranking_nothing_below_a_contrary_reaches_the_objections_conclusion_only_with_one_scale_of_resistance
    (Kind : Type)
    (fireChange creation : Kind)
    (required : Kind → Nat)
    (canDo : Kind → Prop)
    (observed : canDo fireChange)
    (comparison : required creation < required fireChange)
    (downward : ∀ x y, canDo y → required x < required y → canDo x)
    : canDo creation ∧ creation ≠ fireChange := ⟨downward _ _ observed comparison,fun eq => (Nat.ne_of_lt comparison) (congrArg required eq)⟩

/-- ST I. 45.5, arg. 3 A finite product. -/
theorem measuring_only_the_effects_size_makes_two_modes_of_production_require_equal_power
    (Kind : Type)
    (arising creation : Kind)
    (productMagnitude requiredPower : Kind → Nat)
    (measure : Nat → Nat)
    (finiteProduct : productMagnitude arising = productMagnitude creation)
    (sizeAlone : ∀ x, requiredPower x = measure (productMagnitude x))
    : requiredPower arising = requiredPower creation ∧ ¬ (requiredPower arising < requiredPower creation) := by
  have eq : requiredPower arising = requiredPower creation := (sizeAlone _).trans ((congrArg measure finiteProduct).trans (sizeAlone _).symm)
  exact ⟨eq,fun h => (Nat.ne_of_lt h) eq⟩

/-- ST I. 45.5, s. c. The frogs and serpents before Pharaoh. -/
theorem a_good_or_bad_angel_may_bring_a_hidden_seed_to_suitable_conditions_without_producing_its_being
    (Kind Person : Type)
    (goodAct evilAct : Kind)
    (uses : Kind → Person → Prop)
    (creates : Kind → Prop)
    (materials : (∃ s, uses goodAct s) ∧ (∃ s, uses evilAct s))
    (total : ∀ a, creates a → (∀ s, ¬ uses a s))
    : (¬ creates goodAct ∧ ¬ creates evilAct) ∧ ¬ (∀ a, (∃ s, uses a s) → creates a) := by
  have good := Lombard.seed_mediation_is_not_creation_from_nothing goodAct uses creates materials.1 total
  have bad := Lombard.seed_mediation_is_not_creation_from_nothing evilAct uses creates materials.2 total
  exact ⟨⟨good,bad⟩,fun law => bad (law _ materials.2)⟩

/-- ST I. 45.5, co. Being and being such. -/
theorem communicating_a_determinate_perfection_presupposes_the_being_of_its_recipient
    (Kind Person : Type)
    (mind : Person)
    (illumination origination : Kind)
    (receives previouslyExists : Person → Kind → Prop)
    (recipient : receives mind illumination)
    (illuminationPresupposes : ∀ x, receives x illumination → previouslyExists x illumination)
    (origin : ∀ x, ¬ previouslyExists x origination)
    : (receives mind illumination ∧ previouslyExists mind illumination) ∧ illumination ≠ origination := by
  have prior := illuminationPresupposes _ recipient
  exact ⟨⟨recipient,prior⟩,fun eq => origin _ (eq ▸ prior)⟩

/-- ST I. 45.5, co. The first intelligence in Avicenna’s account. -/
theorem avicennas_distinct_respects_of_intellection_explain_how_one_first_intelligence_can_be_assigned_three_effects
    (Kind Person : Type)
    (towardFirst towardSelf asPossible : Kind)
    (lowerMind celestialSoul celestialBody : Person)
    (issuesIn : Kind → Person)
    (account : (issuesIn towardFirst = lowerMind ∧ issuesIn towardSelf = celestialSoul) ∧ issuesIn asPossible = celestialBody)
    (distinctions : (lowerMind ≠ celestialSoul ∧ lowerMind ≠ celestialBody) ∧ celestialSoul ≠ celestialBody)
    : (towardFirst ≠ towardSelf ∧ towardFirst ≠ asPossible) ∧ towardSelf ≠ asPossible := by
  exact ⟨⟨fun eq => distinctions.1.1 (account.1.1.symm.trans ((congrArg issuesIn eq).trans account.1.2)),fun eq => distinctions.1.2 (account.1.1.symm.trans ((congrArg issuesIn eq).trans account.2))⟩,fun eq => distinctions.2 (account.1.2.symm.trans ((congrArg issuesIn eq).trans account.2))⟩

/-- ST I. 45.5, co. The axe and the bench. -/
theorem an_axe_can_contribute_a_cut_to_the_bench_while_creation_excludes_even_a_subject_for_that_cut
    (Kind Person : Type)
    (axe : Person)
    (instrumental : Person → Prop)
    (disposes usesMaterial : Person → Kind → Prop)
    (creates : Person → Prop)
    (tool : instrumental axe)
    (operation : ∀ a, instrumental a → (∃ opn, disposes a opn))
    (matter : ∀ a opn, disposes a opn → (∃ m, usesMaterial a m))
    (total : ∀ a m, creates a → ¬ usesMaterial a m)
    : (∃ m, usesMaterial axe m) ∧ (∀ a, instrumental a → ¬ creates a) := by
  have requires := a_dispositive_instrument_needs_a_subject_for_its_proper_operation instrumental disposes usesMaterial operation matter
  refine ⟨requires _ tool,?_⟩
  intro a h c
  obtain ⟨m,used⟩ := requires _ h
  exact total _ _ c used

/-- ST I. 45.5, co. The special case of a bodily agent. -/
theorem an_action_by_touch_or_motion_has_a_patient_and_therefore_cannot_explain_the_patients_absolute_being
    (Kind Person : Type)
    (actsByBody : Kind → Prop)
    (touches moves presupposes : Kind → Person → Prop)
    (creates : Kind → Prop)
    (alternatives : ∀ a, actsByBody a → (∃ p, touches a p ∨ moves a p))
    (touchRule : ∀ a p, touches a p → presupposes a p)
    (moveRule : ∀ a p, moves a p → presupposes a p)
    (total : ∀ a p, creates a → ¬ presupposes a p)
    : ∀ a, actsByBody a → ((∃ p, presupposes a p) ∧ ¬ creates a) := by
  intro a h
  obtain ⟨p,k⟩ := alternatives _ h
  have prior := k.elim (touchRule _ _) (moveRule _ _)
  exact ⟨⟨p,prior⟩,fun c => total _ _ c prior⟩

/-- ST I. 45.5, ad 1 A parent as a proposed cause of itself. -/
theorem a_human_parent_can_be_the_cause_of_human_nature_in_this_child_without_being_the_cause_of_every_instance_of_that_nature
    (Person : Type)
    (parent child : Person)
    (human : Person → Prop)
    (causesInstance : Person → Person → Prop)
    (humanParent : human parent)
    (generation : causesInstance parent child)
    (irreflexive : ∀ x, ¬ causesInstance x x)
    : (causesInstance parent child ∧ child ≠ parent) ∧ ¬ (∀ x, human x → causesInstance parent x) := ⟨⟨generation,fun eq => irreflexive parent (eq ▸ generation)⟩,fun universal => irreflexive parent (universal _ humanParent)⟩

/-- ST I. 45.5, ad 1 Paternity in heaven. -/
theorem angelic_illumination_can_ground_a_derivative_paternity_without_the_generation_of_a_second_subsistent_form
    (Person : Type)
    (higher lower : Person)
    (illuminates requiresBearer receivesPaternalName originatesBeing : Person → Person → Prop)
    (light : illuminates higher lower)
    (reception : ∀ x y, illuminates x y → requiresBearer x y)
    (analogy : ∀ x y, illuminates x y → receivesPaternalName x y)
    (total : ∀ x y, originatesBeing x y → ¬ requiresBearer x y)
    : (receivesPaternalName higher lower ∧ ¬ originatesBeing higher lower) ∧ ¬ (∀ x y, receivesPaternalName x y → originatesBeing x y) := by
  have name := analogy _ _ light
  have no := fun h => total _ _ h (reception _ _ light)
  exact ⟨⟨name,no⟩,fun law => no (law _ _ name)⟩

/-- ST I. 45.5, ad 2 Two respects of resistance. -/
theorem a_contrary_can_bind_a_present_capacity_while_absolute_creation_presupposes_no_capacity_to_unbind
    (Kind Person : Type)
    (conversion creation : Kind)
    (water : Person)
    (restrains capacityIn : Kind → Person → Prop)
    (waterData : restrains conversion water)
    (binding : ∀ a p, restrains a p → capacityIn a p)
    (creationData : ∀ p, ¬ capacityIn creation p)
    : (capacityIn conversion water ∧ (∀ p, ¬ restrains creation p)) ∧ conversion ≠ creation := by
  have bound := binding _ _ waterData
  exact ⟨⟨bound,fun p h => creationData p (binding _ _ h)⟩,fun eq => creationData _ (eq ▸ bound)⟩

/-- ST I. 45.5, ad 3 The mode of producing heat. -/
theorem a_faster_heating_of_the_same_finite_product_refutes_measuring_power_by_product_size_alone
    (Kind : Type)
    (faster slower : Kind)
    (level duration power : Kind → Nat)
    (sameEnd : level faster = level slower)
    (timeDifference : duration faster < duration slower)
    (heating : ∀ x y, level x = level y → duration x < duration y → power y < power x)
    : power slower < power faster ∧ ¬ (∀ x y, level x = level y → power x = power y) := by
  have stronger := heating _ _ sameEnd timeDifference
  exact ⟨stronger,fun law => (Nat.ne_of_lt stronger) (law _ _ sameEnd).symm⟩

/-- ST I. 45.5, ad 3 The disproportion between no potentiality and a natural potentiality. -/
theorem an_agent_whose_finite_power_presupposes_some_passive_capacity_cannot_create_without_a_subject
    (Kind Person : Type)
    (creature finitePower creates produces : Person → Prop)
    (usesCapacity : Person → Kind → Prop)
    (bounded : ∀ a, creature a → finitePower a)
    (naturalMeasure : ∀ a, finitePower a → produces a → (∃ p, usesCapacity a p))
    (operation : ∀ a, creates a → produces a)
    (fromNothing : ∀ a p, creates a → ¬ usesCapacity a p)
    : (∀ a, creates a → ¬ finitePower a) ∧ (∀ a, creature a → ¬ creates a) := by
  have exceeds : ∀ a, creates a → ¬ finitePower a := by
    intro a h bound
    obtain ⟨p,w⟩ := naturalMeasure a bound (operation _ h)
    exact fromNothing _ _ h w
  exact ⟨exceeds,fun a h c => exceeds _ c (bounded _ h)⟩

end Aquinas.Prima
