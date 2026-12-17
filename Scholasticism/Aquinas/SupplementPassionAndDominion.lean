import Scholasticism.Aquinas.SupplementIndividualDifferencesAndActs

namespace Aquinas.Supplement

/-- ST Suppl. 82.1, arg. 1 Mortality in the definition of a human being. -/
theorem placing_mortality_in_an_invariant_definition_of_human_nature_would_entail_passibility
    (Person : Type)
    (saint : Person)
    (human mortal passible : Person → Prop)
    (humanity : human saint)
    (definitionUsed : ∀ x, human x → mortal x)
    (vulnerable : ∀ x, mortal x → passible x)
    : mortal saint ∧ passible saint := ⟨definitionUsed _ humanity,vulnerable _ (definitionUsed _ humanity)⟩

/-- ST Suppl. 82.1, arg. 2 An argument from matter shared with the elements. -/
theorem shared_matter_yields_vulnerability_only_if_its_remaining_potential_can_be_actualized
    (Kind : Type)
    (body element : Kind)
    (commonMatter canTakeForm affectedBy : Kind → Kind → Prop)
    (material : commonMatter body element)
    (possibility : ∀ a b, commonMatter a b → canTakeForm a b)
    (freedom : ∀ a b, canTakeForm a b → affectedBy a b)
    : canTakeForm body element ∧ affectedBy body element := ⟨possibility _ _ material,freedom _ _ (possibility _ _ material)⟩

/-- ST Suppl. 82.1, arg. 3 The contraries within a mixed body. -/
theorem opposed_constituents_entail_damaging_action_only_if_their_interaction_can_escape_regulation
    (Kind : Type)
    (hot cold : Kind)
    (contrary opposedAction : Kind → Kind → Prop)
    (harmful : Prop)
    (composition : contrary hot cold)
    (instrument : ∀ a b, contrary a b → opposedAction a b)
    (liable : opposedAction hot cold → harmful)
    : harmful := liable (instrument hot cold composition)

/-- ST Suppl. 82.1, arg. 4 Retained humours and the possibility of illness. -/
theorem retaining_a_determinate_humor_entails_possible_illness_only_with_the_objections_conflict_assumption
    (conflict : BodilyMoistureRole → Prop)
    (illness : Prop)
    (coexistence : retainedMoisture .determinateHumor = true → conflict .determinateHumor)
    (morbidity : conflict .determinateHumor → illness)
    : illness := morbidity (coexistence ((the_medieval_classification_retains_determinate_constituents_and_incorporated_moisture_while_excluding_waste_export_and_transit _).2 (Or.inl rfl)))

/-- ST Suppl. 82.1, arg. 5 Scars as the alleged greater defect. -/
theorem the_argument_from_scars_to_passibility_requires_counting_the_visible_mark_as_a_present_defect
    (scar vulnerability : Nat)
    (permitted : Nat → Prop)
    (rank : vulnerability ≤ scar)
    (visibleDefect : permitted scar)
    (downward : ∀ a b, a ≤ b → permitted b → permitted a)
    : permitted vulnerability := downward _ _ rank visibleDefect

/-- ST Suppl. 82.1, s. c. 1 What is raised in incorruption. -/
theorem pauls_incorruption_excludes_the_passibility_that_carries_a_capacity_for_corruption
    (Person : Type)
    (saint : Person)
    (canCorrupt canSuffer : Person → Prop)
    (gospel : ¬ canCorrupt saint)
    (intensification : ∀ x, canSuffer x → canCorrupt x)
    : ¬ canSuffer saint := fun h => gospel (intensification _ h)

/-- ST Suppl. 82.1, s. c. 2 The strength attributed to the risen body. -/
theorem a_body_that_no_agent_can_overpower_escapes_every_harm_that_requires_overpowering
    (Person : Type)
    (saint : Person)
    (strength : Person → Nat)
    (injures : Person → Person → Prop)
    (maximal : ∀ x, strength x ≤ strength saint)
    (victory : ∀ x y, injures x y → strength y < strength x)
    : ¬ (∃ x, injures x saint) := fun ⟨x,h⟩ => Nat.not_lt_of_ge (maximal x) (victory _ _ h)

/-- ST Suppl. 82.1, co. Why removing elemental qualities cannot explain the gift. -/
theorem retaining_an_elements_constitutive_cause_excludes_complete_removal_of_its_proper_quality_under_the_first_accounts_own_principles
    (Kind : Type)
    (element : Kind)
    (causeRemains properQuality : Kind → Prop)
    (retention : causeRemains element)
    (consequence : ∀ e, causeRemains e → properQuality e)
    : properQuality element ∧ ¬ (causeRemains element ∧ ¬ properQuality element) := ⟨consequence _ retention,fun h => h.2 (consequence _ h.1)⟩

/-- ST Suppl. 82.1, co. Why an external prohibition cannot be the whole account. -/
theorem the_variety_of_mixed_tissues_in_the_authors_elemental_theory_excludes_suspending_every_elemental_action
    (Kind : Type)
    (flesh bone : Kind)
    (mixture : Kind → Nat)
    (acts : Kind → Prop)
    (complexions : mixture flesh ≠ mixture bone)
    (causal : ∀ x y, mixture x ≠ mixture y → (acts x ∨ acts y))
    : ¬ (∀ x, ¬ acts x) := fun h => (causal _ _ complexions).elim (h _) (h _)

/-- ST Suppl. 82.1, co. A protection possible in the present life. -/
theorem the_same_external_prevention_can_occur_without_the_intrinsic_gift_it_is_supposed_to_explain
    (Kind : Type)
    (current : Kind)
    (externallyPreserved hasGift : Kind → Prop)
    (intervention : externallyPreserved current ∧ ¬ hasGift current)
    : ¬ (∀ k, externallyPreserved k → hasGift k) := fun h => intervention.2 (h _ intervention.1)

/-- ST Suppl. 82.1, co. The alleged predominance of a fifth body. -/
theorem the_fifth_body_explanation_requires_a_constituent_excluded_by_the_authors_account_of_human_composition
    (celestialConstituent governsElements naturalExplanation : Prop)
    (composition : ¬ celestialConstituent)
    (requiredCause : naturalExplanation → governsElements)
    (substrate : governsElements → celestialConstituent)
    : ¬ naturalExplanation := fun h => composition (substrate (requiredCause h))

/-- ST Suppl. 82.1, co. The limit of the proposed natural cause. -/
theorem a_solely_celestial_natural_cause_conflicts_with_the_attribution_of_glorious_transformation_to_christ
    (propertyOfGlory christTransforms purelyNatural : Prop)
    (revelation : christTransforms)
    (kindOfEffect : christTransforms → propertyOfGlory)
    (causalLimit : purelyNatural → ¬ propertyOfGlory)
    : propertyOfGlory ∧ ¬ purelyNatural := ⟨kindOfEffect revelation,fun h => causalLimit h (kindOfEffect revelation)⟩

/-- ST Suppl. 82.1, co. The elemental residue under celestial predominance. -/
theorem adding_celestial_predominance_does_not_remove_elemental_potency_while_its_essential_principles_remain
    (dominates elementalPrinciples materialPotency : Prop)
    (persistence : dominates → elementalPrinciples)
    (follows : elementalPrinciples → materialPotency)
    : ¬ (dominates ∧ ¬ materialPotency) := fun h => h.2 (follows (persistence h.1))

/-- ST Suppl. 82.1, co. Reception, displacement and complete dominion. -/
theorem unbroken_dominion_excludes_every_harmful_alteration_that_would_displace_the_bodys_proper_form
    (Kind : Type)
    (receiving : Kind)
    (harms displaces weakens receptive : Kind → Prop)
    (ordered : ∀ k, ¬ weakens k)
    (action : ∀ k, harms k → displaces k)
    (lossOfRule : ∀ k, displaces k → weakens k)
    (receives : receptive receiving)
    : (∀ k, ¬ harms k) ∧ receptive receiving := ⟨fun k h => ordered k (lossOfRule k (action k h)),receives⟩

/-- ST Suppl. 82.1, ad 1 The two replies to the mortal-animal definition. -/
theorem retaining_constitutive_contraries_across_states_does_not_make_mortality_an_essential_predicate
    (Kind : Type)
    (current restored : Kind)
    (composite mortal : Kind → Prop)
    (states : composite current ∧ composite restored)
    (present : mortal current)
    (glory : ¬ mortal restored)
    : (∃ k, composite k ∧ mortal k) ∧ ¬ (∀ k, composite k → mortal k) := ⟨⟨current,states.1,present⟩,fun h => glory (h _ states.2)⟩

/-- ST Suppl. 82.1, ad 2 Bound and free potency across successive changes. -/
theorem a_bound_potency_can_persist_without_any_admissible_finite_stage_realizing_the_contrary
    (state : Nat → Nat)
    (properDisposition contrary : Nat)
    (initialState : state 0 = properDisposition)
    (unbroken : ∀ n, state n = properDisposition → state (n + 1) = properDisposition)
    (incompatible : properDisposition ≠ contrary)
    : ∀ n, state n ≠ contrary := by
  have stable : ∀ n, state n = properDisposition := by
    intro n
    induction n with
    | zero => exact initialState
    | succ n ih => exact unbroken n ih
  exact fun n h => incompatible ((stable n).symm.trans h)

/-- ST Suppl. 82.1, ad 3 Elemental operations under the soul’s government. -/
theorem an_instrument_conformed_to_its_principal_agent_cannot_injure_what_that_agent_preserves
    (Kind : Type)
    (elemental conforms destructive : Kind → Prop)
    (instrument : ∀ k, elemental k → conforms k)
    (preservation : ∀ k, conforms k → ¬ destructive k)
    : ¬ (∃ k, elemental k ∧ destructive k) := fun ⟨k,act,h⟩ => preservation _ (instrument _ act) h

/-- ST Suppl. 82.1, ad 4 The furnace and selective effects. -/
theorem a_furnaces_distinct_effects_on_wood_and_on_the_youths_exclude_a_uniform_action_rule
    (Kind : Type)
    (wood youth : Kind)
    (exposed burns : Kind → Prop)
    (furnace : exposed wood ∧ exposed youth)
    (outcomes : burns wood ∧ ¬ burns youth)
    : (∃ k, exposed k ∧ burns k) ∧ ¬ (∀ k, exposed k → burns k) := ⟨⟨wood,furnace.1,outcomes.1⟩,fun h => outcomes.2 (h _ furnace.2)⟩

/-- ST Suppl. 82.1, ad 5 Scars as signs of virtue. -/
theorem a_visible_sign_of_martyrdom_is_compatible_with_the_restoration_of_an_amputated_member
    (Kind : Type)
    (scar limb : Kind)
    (visible missing restored : Kind → Prop)
    (sign : visible scar ∧ ¬ missing scar)
    (restoredMember : restored limb)
    (integrity : ∀ k, restored k → ¬ missing k)
    : (∃ k, visible k ∧ ¬ missing k) ∧ ¬ missing limb := ⟨⟨scar,sign.1,sign.2⟩,integrity _ restoredMember⟩

end Aquinas.Supplement
