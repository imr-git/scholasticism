import Scholasticism.Aquinas.SupplementPassionAndDominion

namespace Aquinas.Supplement

/-- ST Suppl. 82.2, arg. 1 What the gloss assigns equally. -/
theorem universal_incapacity_to_suffer_gives_equivalence_of_the_privations_for_every_pair
    (Person : Type)
    (susceptible : Person → Prop)
    (incorrupt : ∀ x, ¬ susceptible x)
    : ∀ a b, (¬ susceptible a ↔ ¬ susceptible b) := fun a b => ⟨fun _ => incorrupt b,fun _ => incorrupt a⟩

/-- ST Suppl. 82.2, arg. 2 Negation admits no remainder. -/
theorem two_empty_classes_of_injurious_events_have_identical_membership
    (Kind : Type)
    (harmsFirst harmsSecond : Kind → Prop)
    (firstFree : ¬ (∃ e, harmsFirst e))
    (secondFree : ¬ (∃ e, harmsSecond e))
    : ∀ e, harmsFirst e ↔ harmsSecond e := fun e => ⟨fun h => False.elim (firstFree ⟨e,h⟩),fun h => False.elim (secondFree ⟨e,h⟩)⟩

/-- ST Suppl. 82.2, arg. 3 The comparison with white unmixed with black. -/
theorem absence_of_any_admixture_gives_no_ranking_by_residual_passibility
    (first second : Nat)
    (rankByResidue : Nat → Nat)
    (pureFirst : first = 0)
    (pureSecond : second = 0)
    : rankByResidue first = rankByResidue second := congrArg rankByResidue (pureFirst.trans pureSecond.symm)

/-- ST Suppl. 82.2, s. c. 1 Proportion between merit and reward. -/
theorem a_strictly_proportional_reward_distinguishes_unequal_merits
    (first second : Nat)
    (reward : Nat → Nat)
    (greaterMerit : first < second)
    (proportional : ∀ i j, i < j → reward i < reward j)
    : reward first ≠ reward second := Nat.ne_of_lt (proportional _ _ greaterMerit)

/-- ST Suppl. 82.2, s. c. 2 Paul’s stars as a comparison between gifts. -/
theorem variation_in_clarity_requires_a_comparability_premise_to_yield_variation_in_impassibility
    (Person : Type)
    (first second : Person)
    (brightness cause : Person → Nat)
    (stars : brightness first < brightness second)
    (analogy : ∀ x y, brightness x < brightness y → cause x < cause y)
    : cause first ≠ cause second := Nat.ne_of_lt (analogy _ _ stars)

/-- ST Suppl. 82.2, co. Identical immunity and unequal causal strength. -/
theorem two_unequal_causes_can_each_exclude_every_injurious_force_in_the_same_domain
    (ceiling weaker stronger : Nat)
    (force : Nat → Nat)
    (bounded : ∀ e, force e ≤ ceiling)
    (adequate : ceiling ≤ weaker)
    (differing : weaker < stronger)
    : (∀ e, ¬ weaker < force e) ∧ (∀ e, ¬ stronger < force e) ∧ weaker ≠ stronger := by
  refine ⟨?_,?_,Nat.ne_of_lt differing⟩
  · exact fun e => Nat.not_lt_of_ge (Nat.le_trans (bounded e) adequate)
  · exact fun e => Nat.not_lt_of_ge (Nat.le_trans (bounded e) (Nat.le_trans adequate (Nat.le_of_lt differing)))

/-- ST Suppl. 82.2, ad 1 The scope of the gloss. -/
theorem equal_incapacity_in_the_gloss_leaves_unequal_governing_causes_possible
    (bound lower higher : Nat)
    (force : Nat → Nat)
    (limited : ∀ e, force e ≤ bound)
    (enough : bound ≤ lower)
    (degree : lower < higher)
    : (∀ e, (lower < force e ↔ higher < force e)) ∧ lower ≠ higher := by
  obtain ⟨h,k,d⟩ := two_unequal_causes_can_each_exclude_every_injurious_force_in_the_same_domain bound lower higher force limited enough degree
  exact ⟨fun e => ⟨fun v => False.elim (h e v),fun v => False.elim (k e v)⟩,d⟩

/-- ST Suppl. 82.2, ad 2 Darkness behind additional obstacles. -/
theorem adding_obstructions_to_a_fully_blocked_light_path_does_not_make_its_transmission_less_than_zero
    (light first extra : Nat)
    (blocked : light ≤ first)
    (more : 0 < extra)
    : light - first = 0 ∧ light - (first + extra) = 0 ∧ first < first + extra := by omega

/-- ST Suppl. 82.2, ad 3 Approaching the positive terminus. -/
theorem approach_to_a_positive_terminus_supplies_an_order_even_where_no_contrary_remains
    (lower higher goal : Nat)
    (steps : lower < higher ∧ higher ≤ goal)
    : goal - higher < goal - lower := by omega

/-- ST Suppl. 82.3, arg. 1 The disputed sense of passion in perception. -/
theorem aristotles_description_of_sensing_as_passive_excludes_sensation_only_if_every_reception_is_an_injury
    (Kind : Type)
    (senses receives harmful : Kind → Prop)
    (aristotle : ∀ e, senses e → receives e)
    (identification : ∀ e, receives e → harmful e)
    (immune : ∀ e, ¬ harmful e)
    : ∀ e, ¬ senses e := fun e h => immune e (identification e (aristotle e h))

/-- ST Suppl. 82.3, arg. 2 The alleged priority of material alteration. -/
theorem prior_material_alteration_would_preclude_sensation_if_it_were_a_necessary_condition_of_intentional_reception
    (Kind : Type)
    (material intentional senses : Kind → Prop)
    (precedence : ∀ e, intentional e → material e)
    (sensing : ∀ e, senses e → intentional e)
    (exclusion : ∀ e, ¬ material e)
    : ∀ e, ¬ senses e := fun e h => exclusion e (precedence e (sensing e h))

/-- ST Suppl. 82.3, arg. 3 Whether a new sense judgment is a new intellectual thought. -/
theorem excluding_all_fresh_judgment_would_exclude_every_new_sensory_reception_that_issues_in_judgment
    (Kind : Type)
    (sensation newJudgment : Kind → Prop)
    (judging : ∀ e, sensation e → newJudgment e)
    (noneNew : ∀ e, ¬ newJudgment e)
    : ¬ (∃ e, sensation e) := fun ⟨e,h⟩ => noneNew e (judging e h)

/-- ST Suppl. 82.3, arg. 4 The premise of competition for attention. -/
theorem a_shared_exhausted_resource_would_leave_no_capacity_for_sensory_activity
    (budget intellectual sensory : Nat)
    (maximum : intellectual = budget)
    (shared : intellectual + sensory ≤ budget)
    : sensory = 0 := by omega

/-- ST Suppl. 82.3, s. c. 1 Every eye will see. -/
theorem johns_every_eye_provides_a_witness_of_actual_sight
    (Person : Type)
    (witness : Person)
    (sees senses : Person → Prop)
    (john : ∀ x, sees x)
    (sight : ∀ x, sees x → senses x)
    : ∃ x, senses x := ⟨witness,sight _ (john witness)⟩

/-- ST Suppl. 82.3, s. c. 2 Sparks among the reeds. -/
theorem actual_motion_supports_actual_sense_only_with_the_contrarys_connection_between_marks_of_life
    (Person : Type)
    (blessed : Person)
    (moves alive senses : Person → Prop)
    (wisdom : moves blessed ∧ alive blessed)
    (connection : ∀ x, alive x → moves x → senses x)
    : ∃ x, moves x ∧ senses x := ⟨blessed,wisdom.1,connection _ wisdom.2 wisdom.1⟩

/-- ST Suppl. 82.3, co. Why the article begins with waking life. -/
theorem full_waking_perfection_excludes_the_unexercised_sensibility_compared_to_sleep
    (Kind : Type)
    (risen : Kind)
    (fullyAwake dormant senses : Kind → Prop)
    (perfectLife : fullyAwake risen)
    (contrast : ∀ k, dormant k → ¬ fullyAwake k)
    (alternatives : senses risen ∨ dormant risen)
    : senses risen := alternatives.elim id (fun h => False.elim (contrast _ h perfectLife))

/-- ST Suppl. 82.3, co. Why a purely outgoing act would change the power. -/
theorem a_wholly_outgoing_act_cannot_be_the_same_receptive_sensory_power_under_the_species_preservation_premise
    (Kind : Type)
    (sight : Kind)
    (outwardOnly receptive samePower : Kind → Prop)
    (faculty : samePower sight)
    (preservation : ∀ k, samePower k → receptive k)
    (emission : ∀ k, outwardOnly k → ¬ receptive k)
    : ¬ outwardOnly sight := fun h => emission _ h (preservation _ faculty)

/-- ST Suppl. 82.3, co. Why internal imagery does not suffice. -/
theorem an_inner_image_without_an_external_object_cannot_supply_the_articles_criterion_for_external_sensation
    (Kind : Type)
    (image : Kind)
    (appears externalObject sense : Kind → Prop)
    (innerImage : appears image ∧ ¬ externalObject image)
    (criterion : ∀ e, sense e → externalObject e)
    : (∃ e, appears e ∧ ¬ sense e) ∧ ¬ sense image := by
  have noSense : ¬ sense image := fun h => innerImage.2 (criterion _ h)
  exact ⟨⟨image,innerImage.1,noSense⟩,noSense⟩

/-- ST Suppl. 82.3, co. The white object and its image in the pupil. -/
theorem reception_of_an_external_sensible_quality_can_yield_perception_without_the_organ_acquiring_that_quality
    (Kind : Type)
    (object pupil : Kind)
    (white : Kind → Prop)
    (receivesFrom sees : Kind → Kind → Prop)
    (externalWhite : white object)
    (representation : receivesFrom pupil object ∧ ¬ white pupil)
    (sense : ∀ organ source, receivesFrom organ source → white source → sees organ source)
    : sees pupil object ∧ ¬ white pupil ∧ object ≠ pupil := ⟨sense _ _ representation.1 externalWhite,representation.2,fun h => representation.2 (h ▸ externalWhite)⟩

/-- ST Suppl. 82.3, ad 1 Why the first objection equivocates. -/
theorem the_governance_argument_preserves_receptive_sensation_while_excluding_the_injury_that_displaces_form
    (Kind : Type)
    (event : Kind)
    (harms displaces weakens receives senses : Kind → Prop)
    (ordered : ∀ k, ¬ weakens k)
    (action : ∀ k, harms k → displaces k)
    (lossOfRule : ∀ k, displaces k → weakens k)
    (stimulus : receives event)
    (sensing : ∀ k, receives k → senses k)
    : senses event ∧ (∀ k, ¬ harms k) := by
  obtain ⟨immune,reception⟩ := unbroken_dominion_excludes_every_harmful_alteration_that_would_displace_the_bodys_proper_form Kind event harms displaces weakens receives ordered action lossOfRule stimulus
  exact ⟨sensing _ reception,immune⟩

/-- ST Suppl. 82.3, ad 2 A recipient’s mode sets the terms of reception. -/
theorem priority_in_double_reception_does_not_make_material_change_necessary_for_intentional_reception_alone
    (Kind : Type)
    (air object : Kind)
    (material intentional : Kind → Prop)
    (medium : intentional air ∧ ¬ material air)
    (solid : material object ∧ ¬ intentional object)
    : ¬ (∀ k, intentional k → material k) ∧ ¬ (∀ k, material k → intentional k) := ⟨fun h => medium.2 (h air medium.1),fun h => solid.2 (h object solid.1)⟩

/-- ST Suppl. 82.3, ad 3 New seeing of an already known thing. -/
theorem seeing_an_already_known_object_can_add_a_sensory_judgment_without_adding_an_intellectual_judgment
    (Kind : Type)
    (fact : Kind)
    (freshlySeen knownBefore newlyLearned sensoryJudgment : Kind → Prop)
    (recognized : freshlySeen fact ∧ knownBefore fact)
    (judgment : ∀ x, freshlySeen x → sensoryJudgment x)
    (oldKnowledge : ∀ x, knownBefore x → ¬ newlyLearned x)
    : sensoryJudgment fact ∧ ¬ newlyLearned fact := ⟨judgment _ recognized.1,oldKnowledge _ recognized.2⟩

/-- ST Suppl. 82.3, ad 4 Perception in light of a known principle. -/
theorem attention_to_an_instance_can_support_attention_to_the_principle_that_explains_it
    (Kind : Type)
    (sample rule : Kind)
    (attending : Kind → Prop)
    (understoodThrough : Kind → Kind → Prop)
    (practice : attending sample ∧ understoodThrough sample rule)
    (exercise : ∀ x y, attending x → understoodThrough x y → attending y)
    : attending sample ∧ attending rule := ⟨practice.1,exercise _ _ practice.1 practice.2⟩

/-- ST Suppl. 82.3, ad 4 Two replies to competition between faculties. -/
theorem simultaneous_intense_operations_fit_when_each_faculty_has_its_own_sufficient_capacity
    (intellect sense budgetI budgetS : Nat)
    (firstFull : intellect = budgetI)
    (secondFull : sense = budgetS)
    (positive : 0 < budgetS)
    : intellect + sense = budgetI + budgetS ∧ budgetI < intellect + sense := by omega

end Aquinas.Supplement
