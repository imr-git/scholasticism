import Scholasticism.Lombard.MissionsAndGuardiansArguments
import Scholasticism.Aquinas.WhatAnImmaterialIntelligenceCanReceive

namespace Aquinas.Prima

/-- ST I. 50.3, arg. 1 Must everything countable have continuous parts. -/
theorem if_every_plurality_required_dividing_a_continuous_subject_there_could_be_no_angelic_plurality
    (Kind : Type)
    (angels : Kind)
    (many divisible continuous : Kind → Prop)
    (number : ∀ x, many x → divisible x)
    (quantity : ∀ x, divisible x → continuous x)
    (incorporeal : ¬ continuous angels)
    : ¬ divisible angels ∧ ¬ many angels := by
  have no := fun h => incorporeal (quantity _ h)
  exact ⟨no,fun h => no (number _ h)⟩

/-- ST I. 50.3, arg. 2 How the objection measures nearness to unity. -/
theorem proximity_to_one_implies_a_smaller_population_only_if_the_order_of_ranks_determines_population
    (Kind : Type)
    (higher lower : Kind)
    (proximity population : Kind → Nat)
    (ranks : proximity lower < proximity higher)
    (transfer : ∀ x y, proximity x < proximity y → population y < population x)
    : population higher < population lower ∧ ¬ (population lower ≤ population higher) := by
  have c := transfer _ _ ranks
  exact ⟨c,Nat.not_le_of_lt c⟩

/-- ST I. 50.3, arg. 3 The counting premise behind the astronomical argument. -/
theorem three_distinct_movers_cannot_all_have_distinct_assignments_if_only_two_motions_are_available
    (Person : Type)
    (first second third : Person)
    (motion : Person → Bool)
    (different : (first ≠ second ∧ second ≠ third) ∧ first ≠ third)
    : (motion first = motion second ∨ motion second = motion third ∨ motion first = motion third) ∧ ¬ (∀ x y, motion x = motion y → x = y) := by
  have collision : motion first = motion second ∨ motion second = motion third ∨ motion first = motion third := by
    cases motion first <;> cases motion second <;> cases motion third <;> simp
  refine ⟨collision,?_⟩
  intro inj
  rcases collision with x|x|x
  · exact different.1.1 (inj _ _ x)
  · exact different.1.2 (inj _ _ x)
  · exact different.2 (inj _ _ x)

/-- ST I. 50.3, arg. 4 One source and a multiplicity of recipients. -/
theorem a_common_ray_would_require_different_bodily_recipients_only_if_every_distinction_in_its_effects_arose_from_the_recipient
    (Kind : Type)
    (first second : Kind)
    (endpoint : Kind → Kind)
    (celestial : Kind → Prop)
    (effects : first ≠ second)
    (materialRule : ∀ x y, x ≠ y → endpoint x ≠ endpoint y)
    (receivers : celestial (endpoint first) ∧ celestial (endpoint second))
    : ∃ a b, (celestial a ∧ celestial b) ∧ a ≠ b := ⟨endpoint first,endpoint second,receivers,materialRule _ _ effects⟩

/-- ST I. 50.3, s. c. Counting the expressions in Daniel’s vision. -/
theorem the_two_scriptural_number_expressions_agree_on_vast_magnitude_but_differ_under_strict_multiplication

    : (1000 * 1000 < 10000 * 10000 ∧ 10000 * 10000 < 10000 * 100000) ∧ (10000 * 100000 : Nat) = 10 * (10000 * 10000) := by decide

/-- ST I. 50.3, s. c. May the two groups be added. -/
theorem the_thousands_ministering_and_those_attending_need_not_be_added_as_disjoint_classes
    (Person Kind : Type)
    (seraph : Person)
    (mission usual : Kind)
    (high : Person → Prop)
    (sent contemplates : Person → Kind → Prop)
    (rank : high seraph)
    (errand : sent seraph mission)
    (ordinary : ¬ sent seraph usual)
    (attendance : ∀ t, contemplates seraph t)
    : (∃ p, sent p mission ∧ contemplates p mission) ∧ ¬ (∀ p, sent p mission → ¬ contemplates p mission) := by
  have h := Lombard.continuous_contemplation_and_a_rare_external_mission_can_belong_to_one_and_the_same_spirit seraph mission usual high sent contemplates rank errand ordinary attendance
  exact ⟨⟨seraph,h.1⟩,fun all => all _ h.1.1 h.1.2⟩

/-- ST I. 50.3, co. Counting the separate patterns of sensible species. -/
theorem a_separate_pattern_cannot_be_the_very_nature_of_a_sensible_species_if_that_nature_requires_matter
    (Kind : Type)
    (pattern nature : Kind)
    (requiresMatter separate : Kind → Prop)
    (sensible : requiresMatter nature)
    (independent : separate pattern)
    (rule : ∀ x, separate x → ¬ requiresMatter x)
    : pattern ≠ nature ∧ ¬ (∀ x y, separate x → requiresMatter y → x = y) := by
  have d : pattern ≠ nature := fun e => rule _ independent (e ▸ sensible)
  exact ⟨d,fun all => d (all _ _ independent sensible)⟩

/-- ST I. 50.3, co. What observation of the heavens leaves open. -/
theorem two_models_with_the_same_observed_mover_can_differ_about_an_additional_intelligence
    (Kind : Type)
    (first second : Kind)
    (observedMover extraIntelligence : Kind → Prop)
    (sameEvidence : observedMover first ∧ observedMover second)
    (alternatives : ¬ extraIntelligence first ∧ extraIntelligence second)
    : (first ≠ second ∧ (observedMover first ↔ observedMover second)) ∧ ¬ (∀ x, observedMover x → extraIntelligence x) := by
  exact ⟨⟨fun e => alternatives.1 (e ▸ alternatives.2),⟨fun _ => sameEvidence.2,fun _ => sameEvidence.1⟩⟩,fun all => alternatives.1 (all _ sameEvidence.1)⟩

/-- ST I. 50.3, co. Counting the senses of the word angel. -/
theorem maimonidess_broader_use_of_angel_can_include_a_human_envoy_and_a_natural_force_without_reclassifying_them_as_separate_intellects
    (Kind : Type)
    (envoy force mind : Kind)
    (calledAngel separateIntellect : Kind → Prop)
    (names : calledAngel envoy ∧ (calledAngel force ∧ calledAngel mind))
    (natures : ¬ separateIntellect envoy ∧ (¬ separateIntellect force ∧ separateIntellect mind))
    : (envoy ≠ mind ∧ force ≠ mind) ∧ ¬ (∀ x, calledAngel x → separateIntellect x) := by
  exact ⟨⟨fun e => natures.1 (e ▸ natures.2.2),fun e => natures.2.1 (e ▸ natures.2.2)⟩,fun all => natures.1 (all _ names.1)⟩

/-- ST I. 50.3, co. The active intellect in Maimonides’s reported scheme. -/
theorem a_separate_active_intellect_in_addition_to_nine_sphere_intellects_changes_a_literal_count
    (sphereIntellects additionalActive : Nat)
    (scheme : sphereIntellects = 9 ∧ additionalActive = 1)
    : sphereIntellects + additionalActive = 10 ∧ sphereIntellects < sphereIntellects + additionalActive := by omega

/-- ST I. 50.3, co. Why Aquinas considers a great multitude reasonable. -/
theorem greater_perfection_alone_cannot_determine_a_multitude_without_a_rule_relating_perfection_to_the_relevant_measure
    (Kind : Type)
    (material intellectual : Kind)
    (perfection abundance : Kind → Nat)
    (superiority : perfection material < perfection intellectual)
    (correspondence : ∀ x y, perfection x < perfection y → abundance x < abundance y)
    : abundance material < abundance intellectual ∧ material ≠ intellectual := by
  have a := correspondence _ _ superiority
  exact ⟨a,fun e => Nat.ne_of_lt superiority (congrArg perfection e)⟩

/-- ST I. 50.3, co. What Socrates allows in the Parmenides. -/
theorem the_dialogues_assent_about_justice_does_not_settle_its_open_question_about_a_separate_human_form
    (Kind : Type)
    (justice humanity : Kind)
    (assents denies openQuestion : Kind → Prop)
    (positions : assents justice ∧ openQuestion humanity)
    (undecided : ∀ k, openQuestion k → ¬ assents k ∧ ¬ denies k)
    : (assents justice ∧ (¬ assents humanity ∧ ¬ denies humanity)) ∧ justice ≠ humanity := by
  have h := undecided _ positions.2
  exact ⟨⟨positions.1,h⟩,fun e => h.1 (e ▸ positions.1)⟩

/-- ST I. 50.3, ad 1 What individuates the members counted. -/
theorem a_plurality_of_distinct_forms_requires_neither_quantitative_parts_nor_an_underlying_continuum
    (Kind : Type)
    (left right : Kind)
    (form quantitativePart : Kind → Prop)
    (forms : form left ∧ form right)
    (distinguish : left ≠ right)
    (immaterial : ¬ quantitativePart left ∧ ¬ quantitativePart right)
    : (∃ x y, (form x ∧ form y) ∧ x ≠ y) ∧ ¬ (∀ x, form x → quantitativePart x) := ⟨⟨left,right,forms,distinguish⟩,fun all => immaterial.1 (all _ forms.1)⟩

/-- ST I. 50.3, ad 2 Internal simplicity and the number of subjects. -/
theorem simplicity_of_each_member_is_compatible_with_two_numerically_distinct_members
    (Kind : Type)
    (one another : Kind)
    (simple : Kind → Prop)
    (parts : simple one ∧ simple another)
    (distinction : one ≠ another)
    : (∃ x y, (simple x ∧ simple y) ∧ x ≠ y) ∧ ¬ (∀ x y, simple x → simple y → x = y) := ⟨⟨one,another,parts,distinction⟩,fun all => distinction (all _ _ parts.1 parts.2)⟩

/-- ST I. 50.3, ad 3 The direction of final causality. -/
theorem an_intelligence_ordered_to_a_higher_end_would_escape_a_census_based_exclusively_on_observable_motion
    (Kind : Type)
    (superior : Kind)
    (separate orderedToIntellectual observedMotion : Kind → Prop)
    (nature : separate superior ∧ orderedToIntellectual superior)
    (outsideSurvey : ¬ observedMotion superior)
    : (separate superior ∧ orderedToIntellectual superior) ∧ ¬ (∀ x, separate x → observedMotion x) := ⟨nature,fun all => outsideSurvey (all _ nature.1)⟩

/-- ST I. 50.3, ad 4 The source of formal distinction. -/
theorem distinct_orders_conceived_by_one_divine_wisdom_can_distinguish_effects_that_have_no_material_recipient
    (Person Kind : Type)
    (first second : Person)
    (left right : Kind)
    (realizedAs : Person → Kind)
    (materialRecipient : Person → Prop)
    (plan : realizedAs first = left ∧ realizedAs second = right)
    (orders : left ≠ right)
    (noMatter : ¬ materialRecipient first ∧ ¬ materialRecipient second)
    : (first ≠ second ∧ (¬ materialRecipient first ∧ ¬ materialRecipient second)) ∧ ¬ (∀ x y, x ≠ y → materialRecipient x ∨ materialRecipient y) := by
  have d : first ≠ second := fun e => orders (plan.1.symm.trans ((congrArg realizedAs e).trans plan.2))
  exact ⟨⟨d,noMatter⟩,fun all => (all _ _ d).elim noMatter.1 noMatter.2⟩

end Aquinas.Prima
