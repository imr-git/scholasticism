import Scholasticism.Aquinas.SecondaryAgents

namespace Aquinas.Prima

/-- ST I. 7.1, arg. 1 Aristotle on material incompleteness. -/
theorem under_the_material_reading_the_infinite_lacks_a_perfection_that_god_possesses
    (Kind : Type)
    (god : Kind)
    (infinite material incomplete perfect : Kind → Prop)
    (exhaustive : ∀ k, infinite k → material k)
    (materia : ∀ k, material k → incomplete k)
    (fullness : perfect god)
    (contrast : ∀ k, perfect k → ¬ incomplete k)
    : ¬ infinite god := fun h => contrast _ fullness (materia _ (exhaustive _ h))

/-- ST I. 7.1, arg. 2 How quantity enters the objection. -/
theorem an_exclusively_quantitative_sense_of_infinity_excludes_an_incorporeal_subject
    (Kind : Type)
    (god : Kind)
    (infinite quantity body : Kind → Prop)
    (aristotle : ∀ k, infinite k → quantity k)
    (bodily : ∀ k, quantity k → body k)
    (immaterial : ¬ body god)
    : ¬ infinite god := fun h => immaterial (bodily _ (aristotle _ h))

/-- ST I. 7.1, arg. 3 A stone and a determinate identity. -/
theorem the_transfer_from_exclusion_in_place_to_exclusion_in_substance_needs_an_analogy
    (Kind : Type)
    (god stone wood : Kind)
    (substanceBounded : Kind → Prop)
    (stoneCase : god ≠ stone)
    (woodCase : god ≠ wood)
    (analogy : ∀ x y, x ≠ y → substanceBounded x)
    : substanceBounded god ∧ (∃ y, god ≠ y) := ⟨analogy _ _ stoneCase,⟨wood,woodCase⟩⟩

/-- ST I. 7.1, s. c. John of Damascus on the three predicates. -/
theorem the_damascene_testimony_unites_eternity_and_uncircumscribed_being_in_one_subject
    (Kind : Type)
    (god : Kind)
    (infinite eternal circumscribed : Kind → Prop)
    (witness : infinite god ∧ eternal god ∧ ¬ circumscribed god)
    : ∃ k, eternal k ∧ ¬ circumscribed k ∧ infinite k := ⟨god,witness.2.1,witness.2.2,witness.1⟩

/-- ST I. 7.1, co. The two directions of determination. -/
theorem matter_and_form_can_be_limited_by_reception_in_opposite_respects
    (Kind : Type)
    (matter form : Kind)
    (indefinite lacksAct : Kind → Prop)
    (material : indefinite matter ∧ lacksAct matter)
    (formalCase : indefinite form ∧ ¬ lacksAct form)
    : (∃ k, indefinite k ∧ lacksAct k) ∧ ¬ (∀ k, indefinite k → lacksAct k) := ⟨⟨matter,material⟩,fun all => formalCase.2 (all _ formalCase.1)⟩

/-- ST I. 7.1, ad 2 The figure of a quantity. -/
theorem a_quantitative_termination_by_figure_does_not_supply_a_limit_to_unreceived_existence
    (Kind : Type)
    (god : Kind)
    (quantitativeIndefinite susceptibleToFigure quantity : Kind → Prop)
    (matter : ∀ k, quantitativeIndefinite k → susceptibleToFigure k)
    (formalShape : ∀ k, susceptibleToFigure k → quantity k)
    (beyond : ¬ quantity god)
    : ¬ quantitativeIndefinite god := fun h => beyond (formalShape _ (matter _ h))

/-- ST I. 7.1, ad 3 Subsistent whiteness as a conditional analogy. -/
theorem unreceived_being_is_distinguishable_from_every_received_instance_without_a_further_recipient
    (Kind : Type)
    (god other recipient : Kind)
    (receives : Kind → Kind → Prop)
    (limited : Kind → Prop)
    (noReceiver : ∀ k, ¬ receives k god)
    (creature : receives recipient other)
    (boundary : ∀ k, limited k → (∃ r, receives r k))
    : god ≠ other ∧ ¬ limited god := ⟨fun e => noReceiver recipient (e.symm ▸ creature),subsisting_act_is_unbounded Kind god receives limited boundary noReceiver⟩

/-- ST I. 7.2, arg. 1 From unlimited power to a single effect. -/
theorem the_objection_requires_one_effect_exhibiting_the_full_reach_of_the_power
    (Kind : Type)
    (god : Kind)
    (unboundedEssence unboundedPower effect : Kind → Prop)
    (produces : Kind → Kind → Prop)
    (essence : unboundedEssence god)
    (proportion : ∀ k, unboundedEssence k → unboundedPower k)
    (display : ∀ k, unboundedPower k → (∃ e, produces k e ∧ effect e))
    : ∃ e, produces god e ∧ effect e := display _ (proportion _ essence)

/-- ST I. 7.2, arg. 2 A universal and its singular instances. -/
theorem apprehending_a_universal_entails_unlimited_essence_only_via_two_distinct_transfers
    (Kind : Type)
    (intellect universal : Kind)
    (apprehends : Kind → Kind → Prop)
    (unboundedInstances infinitePower infiniteEssence : Kind → Prop)
    (known : apprehends intellect universal ∧ unboundedInstances universal)
    (reach : ∀ x y, apprehends x y → unboundedInstances y → infinitePower x)
    (nature : ∀ k, infinitePower k → infiniteEssence k)
    : infinitePower intellect ∧ infiniteEssence intellect := by have h := reach _ _ known.1 known.2; exact ⟨h,nature _ h⟩

/-- ST I. 7.2, arg. 3 Prime matter as the proposed instance. -/
theorem prime_matter_supplies_the_objectors_distinct_witness_if_its_potency_counts_as_absolute_infinity
    (Kind : Type)
    (god prime : Kind)
    (indeterminate infinite : Kind → Prop)
    (distinct : prime ≠ god)
    (potency : indeterminate prime)
    (absolute : ∀ k, indeterminate k → infinite k)
    : ∃ k, k ≠ god ∧ infinite k := ⟨prime,distinct,absolute _ potency⟩

/-- ST I. 7.2, s. c. An origin and absolute infinity. -/
theorem a_universal_principle_of_other_beings_excludes_an_absolutely_infinite_creature_on_the_cited_criterion
    (Kind : Type)
    (god : Kind)
    (comesFrom : Kind → Kind → Prop)
    (infinite : Kind → Prop)
    (origin : ∀ k, k ≠ god → comesFrom k god)
    (criterion : ∀ k, infinite k → (∀ source, ¬ comesFrom k source))
    : ∀ k, k ≠ god → ¬ infinite k := fun k other unbounded => criterion k unbounded god (origin _ other)

/-- ST I. 7.2, co. What remains possible in wood. -/
theorem a_piece_of_wood_can_have_a_fixed_substantial_form_and_arbitrarily_many_possible_figures
    (Kind : Type)
    (wood : Kind)
    (formed : Kind → Prop)
    (possibleFigure : Kind → Nat → Prop)
    (substance : formed wood)
    (alternatives : ∀ n, possibleFigure wood n)
    : formed wood ∧ (∀ n, ∃ k, n < k ∧ possibleFigure wood k) := ⟨substance,fun n => ⟨n+1,Nat.lt_succ_self _,alternatives _⟩⟩

/-- ST I. 7.2, ad 1 What omnipotence could produce. -/
theorem producing_an_unproduced_act_of_being_is_contradictory_given_what_production_requires
    (Kind : Type)
    (made receives infinite : Kind → Prop)
    (creation : ∀ k, made k → receives k)
    (subsistence : ∀ k, infinite k → ¬ receives k)
    : ¬ (∃ k, made k ∧ infinite k) := fun ⟨k,m,i⟩ => subsistence _ i (creation _ m)

/-- ST I. 7.2, ad 2 Separate form and an unorganed power. -/
theorem two_modes_of_immaterial_intellection_can_share_indefinite_reach
    (Kind : Type)
    (angel human : Kind)
    (separate freeOfOrgan reachesUniversal : Kind → Prop)
    (spirit : separate angel)
    (embodied : freeOfOrgan human ∧ ¬ separate human)
    (operation : ∀ k, (separate k ∨ freeOfOrgan k) → reachesUniversal k)
    : reachesUniversal angel ∧ reachesUniversal human ∧ ¬ separate human := ⟨operation _ (Or.inl spirit),operation _ (Or.inr embodied.1),embodied.2⟩

/-- ST I. 7.2, ad 3 The range of prime matter. -/
theorem potency_restricted_to_natural_forms_excludes_an_unrestricted_scope_for_prime_matter
    (Kind : Type)
    (outside : Kind)
    (natural possible : Kind → Prop)
    (limit : ∀ k, possible k → natural k)
    (beyond : ¬ natural outside)
    : ¬ possible outside ∧ ¬ (∀ k, possible k) := ⟨fun h => beyond (limit _ h),fun all => beyond (limit _ (all outside))⟩

end Aquinas.Prima
