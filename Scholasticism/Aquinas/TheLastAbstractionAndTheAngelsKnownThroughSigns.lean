import Scholasticism.Aquinas.TheLightInTheEyeAndTheProposedUnionWithASeparateIntellect

namespace Aquinas.Prima

/-- ST I. 88.2, arg. 1 Visible lamps and invisible illumination. -/
theorem the_necessity_of_material_guidance_for_contemplation_does_not_make_every_material_light_a_complete_representation
    (Sign : Type)
    (lamp : Sign)
    (instructs sufficesForEssence : Sign → Prop)
    (ascends : Prop)
    (use : ascends)
    (guidance : ascends → instructs lamp)
    (limitCase : ¬ sufficesForEssence lamp)
    : (instructs lamp ∧ ¬ sufficesForEssence lamp) ∧ ¬ (∀ s, instructs s → sufficesForEssence s) := by
  have h := guidance use
  exact ⟨⟨h,limitCase⟩,fun law => limitCase (law _ h)⟩

/-- ST I. 88.2, arg. 2 What the Damascene’s definition claims. -/
theorem the_damascenes_description_of_an_angel_is_available_to_a_human_while_he_reserves_knowledge_of_its_essential_limits_to_the_creator
    (Knower : Type)
    (reader creator : Knower)
    (canDescribe comprehends : Knower → Prop)
    (different : reader ≠ creator)
    (teaching : canDescribe reader)
    (reserved : ∀ k, comprehends k → k = creator)
    : (canDescribe reader ∧ ¬ comprehends reader) ∧ ¬ (∀ k, canDescribe k → comprehends k) := by
  have h := fun e => different (reserved _ e)
  exact ⟨⟨teaching,h⟩,fun law => h (law _ teaching)⟩

/-- ST I. 88.2, arg. 3 The proposed analogy with one’s own thinking. -/
theorem a_proper_act_distinguishing_one_soul_need_not_identify_the_angel_from_a_material_effect
    (Nature Effect : Type)
    (first second : Nature)
    (effect : Nature → Effect)
    (different : first ≠ second)
    (alike : effect first = effect second)
    : ¬ (∃ recover : Effect → Nature, ∀ x, recover (effect x) = x) := by
  rintro ⟨f,h⟩
  exact different ((h _).symm.trans ((congrArg f alike).trans (h _)))

/-- ST I. 88.2, arg. 4 Finite distance and adequate evidence. -/
theorem a_finite_excess_can_still_prevent_the_measure_of_an_effect_from_determining_the_measure_of_its_cause
    (m : Nat)
    (observed : Nat → Nat)
    (first : observed (m + 1) = m)
    (second : observed (m + 2) = m)
    : (m < m + 1 ∧ m + 1 < m + 2) ∧ ¬ (∀ x y, observed x = observed y → x = y) := by
  refine ⟨⟨by omega,by omega⟩,?_⟩
  intro recover
  have no := recover _ _ (first.trans second.symm)
  omega

/-- ST I. 88.2, s. c. Sense, composition and bodily shape. -/
theorem the_three_comparisons_in_divine_names_limit_three_modes_of_direct_apprehension
    (Object : Type)
    (spirit : Object)
    (intelligible simple incorporeal graspBySense graspByComposition graspByShape : Object → Prop)
    (features : intelligible spirit ∧ simple spirit ∧ incorporeal spirit)
    (sensation : ∀ x, intelligible x → ¬ graspBySense x)
    (parts : ∀ x, simple x → ¬ graspByComposition x)
    (figure : ∀ x, incorporeal x → ¬ graspByShape x)
    : ¬ (graspBySense spirit ∨ graspByComposition spirit ∨ graspByShape spirit) := by
  rintro (hs|hc|hf)
  · exact sensation _ features.1 hs
  · exact parts _ features.2.1 hc
  · exact figure _ features.2.2 hf

/-- ST I. 88.2, co. The last quiddity in Averroes’s report. -/
theorem avempaces_three_candidate_stopping_points_leave_a_simple_quiddity_when_the_other_two_are_excluded
    (Item : Type)
    (limitItem : Item)
    (simple inaccessible privation available separate : Item → Prop)
    (stop : simple limitItem ∨ inaccessible limitItem ∨ privation limitItem)
    (inquiry : available limitItem)
    (access : ∀ x, available x → ¬ inaccessible x)
    (positive : ∀ x, available x → ¬ privation x)
    : simple limitItem ∧ ((∀ x, simple x → separate x) → separate limitItem) := by
  have h : simple limitItem := stop.elim id (fun alt => alt.elim (fun h => (access _ inquiry h).elim) (fun h => (positive _ inquiry h).elim))
  exact ⟨h,fun bridge => bridge _ h⟩

/-- ST I. 88.2, co. Aquinas’s reply by invariance under abstraction. -/
theorem a_kind_preserved_at_successive_abstractions_is_preserved_at_every_finite_stage_including_any_last_stage
    (Object Nature : Type)
    (angel : Object)
    (atStage : Nat → Object)
    (kindOf : Object → Nature)
    (successor : ∀ n, kindOf (atStage (n + 1)) = kindOf (atStage n))
    (difference : kindOf angel ≠ kindOf (atStage 0))
    : (∀ n, kindOf (atStage n) = kindOf (atStage 0)) ∧ (∀ n, atStage n ≠ angel) := by
  have fixed : ∀ n, kindOf (atStage n) = kindOf (atStage 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (successor n).trans ih
  have no := further_abstraction_does_not_cross_an_essential_kind_difference Object Nature (atStage 0) angel kindOf (fun x y => ∃ n, x = atStage n ∧ y = atStage 0) (by rintro x y ⟨n,rfl,rfl⟩; exact fixed n) difference
  exact ⟨fixed,fun n eq => no ⟨n,eq.symm,rfl⟩⟩

/-- ST I. 88.2, co. Averroes’s own question about the middle term. -/
theorem two_senses_of_extracting_a_quiddity_need_a_common_rule_to_carry_the_demonstration_across_them
    (Object : Type)
    (stone angel : Object)
    (materialQuiddity separateQuiddity extractable : Object → Prop)
    (stoneCase : materialQuiddity stone)
    (angelCase : separateQuiddity angel ∧ ¬ extractable angel)
    (materialRule : ∀ x, materialQuiddity x → extractable x)
    : extractable stone ∧ ¬ (∀ x, separateQuiddity x → extractable x) ∧ ¬ materialQuiddity angel := by
  exact ⟨materialRule _ stoneCase,fun all => angelCase.2 (all _ angelCase.1),fun h => angelCase.2 (materialRule _ h)⟩

/-- ST I. 88.2, ad 1 Dissimilar symbols. -/
theorem a_likeness_can_communicate_something_true_about_an_angel_while_its_lions_shape_cannot_be_attributed_literally
    (Feature : Type)
    (meaning lionsShape : Feature)
    (belongsToAngel inFigure : Feature → Prop)
    (figure : inFigure meaning ∧ inFigure lionsShape)
    (conveyed : belongsToAngel meaning)
    (refusal : ¬ belongsToAngel lionsShape)
    : (∃ x, inFigure x ∧ belongsToAngel x) ∧ (∃ x, inFigure x ∧ ¬ belongsToAngel x) ∧ meaning ≠ lionsShape := by
  exact ⟨⟨meaning,figure.1,conveyed⟩,⟨lionsShape,figure.2,refusal⟩,fun eq => refusal (eq ▸ conveyed)⟩

/-- ST I. 88.2, ad 2 The scope of a scientific account. -/
theorem agreement_in_negative_and_relational_descriptions_can_leave_two_essential_accounts_undistinguished
    (Account Description Essence : Type)
    (first second : Account)
    (reports : Account → Description)
    (specific : Account → Essence)
    (same : reports first = reports second)
    (different : specific first ≠ specific second)
    : ¬ (∃ determine : Description → Essence, ∀ a, determine (reports a) = specific a) := by
  rintro ⟨f,h⟩
  exact different ((h _).symm.trans ((congrArg f same).trans (h _)))

/-- ST I. 88.2, ad 3 One’s own act and another agent’s effect. -/
theorem awareness_of_the_soul_through_its_own_act_does_not_equally_measure_the_power_of_another_substance
    (Being Act : Type)
    (soul angel : Being)
    (thought : Act)
    (performs aware : Being → Act → Prop)
    (selfPresent : Being → Prop)
    (adequate : Act → Being → Prop)
    (act : performs soul thought)
    (reflex : ∀ x t, performs x t → aware x t)
    (recognition : ∀ x t, performs x t → aware x t → selfPresent x)
    (proportion : adequate thought soul ∧ ¬ adequate thought angel)
    : selfPresent soul ∧ soul ≠ angel ∧ ¬ (∀ x, adequate thought soul → adequate thought x) := by
  exact ⟨a_mind_perceives_its_existence_through_its_present_operation Being Act soul thought performs aware selfPresent act reflex recognition,fun eq => proportion.2 (eq ▸ proportion.1),fun all => proportion.2 (all _ proportion.1)⟩

/-- ST I. 88.2, ad 4 A common logical genus and distinct natural kinds. -/
theorem the_category_of_substance_can_include_an_angel_and_a_material_thing_while_their_natural_kinds_differ_and_god_falls_outside_the_category
    (Being Nature : Type)
    (stone angel god : Being)
    (essenceDiffers inSubstance : Being → Prop)
    (naturalKind : Being → Nature)
    (creatures : essenceDiffers stone ∧ essenceDiffers angel)
    (category : ∀ x, essenceDiffers x → inSubstance x)
    (natures : naturalKind angel ≠ naturalKind stone)
    (unclassified : ¬ inSubstance god)
    : (inSubstance stone ∧ inSubstance angel) ∧ naturalKind angel ≠ naturalKind stone ∧ angel ≠ god ∧ ¬ (∀ x, inSubstance x → naturalKind x = naturalKind stone) := by
  have ha := category _ creatures.2
  exact ⟨⟨category _ creatures.1,ha⟩,natures,fun eq => unclassified (eq ▸ ha),fun all => natures (all _ ha)⟩

end Aquinas.Prima
