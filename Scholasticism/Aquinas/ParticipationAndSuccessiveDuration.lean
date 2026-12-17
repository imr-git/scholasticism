import Scholasticism.Aquinas.EternityAndItsDefinition

namespace Aquinas.Prima

/-- ST I. 10.3, arg. 1 The plural in Daniel. -/
theorem a_plurality_of_those_called_eternal_requires_several_proper_eternities_only_on_an_injective_reading
    (Person Kind : Type)
    (one two : Person)
    (eternityOf : Person → Kind)
    (plural : one ≠ two)
    (injective : ∀ x y, eternityOf x = eternityOf y → x = y)
    : eternityOf one ≠ eternityOf two := fun h => plural (injective _ _ h)

/-- ST I. 10.3, arg. 2 The fire of Matthew 25. -/
theorem the_name_eternal_applied_to_fire_would_yield_a_nondivine_instance_if_every_use_were_proper
    (Kind : Type)
    (god fire : Kind)
    (calledEternal proper : Kind → Prop)
    (gospel : calledEternal fire)
    (distinction : fire ≠ god)
    (univocal : ∀ k, calledEternal k → proper k)
    : ∃ k, k ≠ god ∧ proper k := ⟨fire,distinction,univocal _ gospel⟩

/-- ST I. 10.3, arg. 3 The truth of demonstrations. -/
theorem necessary_demonstrative_conclusions_would_supply_further_eternal_things_if_necessity_carried_independent_existence
    (Kind : Type)
    (god proposition : Kind)
    (necessary eternal : Kind → Prop)
    (demonstration : necessary proposition)
    (independent : proposition ≠ god)
    (rule : ∀ k, necessary k → eternal k)
    : ∃ k, eternal k ∧ k ≠ god := ⟨proposition,rule _ demonstration,independent⟩

/-- ST I. 10.3, s. c. Jerome to Marcella. -/
theorem jeromes_uniqueness_of_a_beginningless_being_excludes_other_properly_eternal_subjects
    (Kind : Type)
    (god : Kind)
    (begins eternal : Kind → Prop)
    (jerome : ∀ k, k ≠ god → begins k)
    (criterion : ∀ k, eternal k → ¬ begins k)
    : ∀ k, eternal k → k = god := fun k h => Classical.byContradiction (fun other => criterion _ h (jerome _ other))

/-- ST I. 10.3, co. Three modes of participation. -/
theorem long_duration_unending_existence_and_a_stable_vision_are_distinct_reasons_for_the_same_scriptural_name
    (Kind : Type)
    (hill earth blessed : Kind)
    (longLived unending stableVision : Kind → Prop)
    (longCase : longLived hill ∧ ¬ unending hill)
    (beingCase : unending earth ∧ ¬ stableVision earth)
    (vision : stableVision blessed)
    : ¬ (∀ k, longLived k → unending k) ∧ ¬ (∀ k, unending k → stableVision k) ∧ (∃ k, stableVision k) := ⟨fun all => longCase.2 (all _ longCase.1),fun all => beingCase.2 (all _ beingCase.1),⟨blessed,vision⟩⟩

/-- ST I. 10.3, ad 1 Counting the contemplatives. -/
theorem many_contemplating_subjects_can_share_numerically_one_object_of_participation
    (Person Kind : Type)
    (one two : Person)
    (eternityOf : Person → Kind)
    (many : one ≠ two)
    (common : eternityOf one = eternityOf two)
    : ¬ (∀ x y, eternityOf x = eternityOf y → x = y) := fun all => many (all _ _ common)

/-- ST I. 10.3, ad 2 Job’s heat and snow. -/
theorem endless_penalty_can_include_a_successive_change_of_condition
    (Kind : Type)
    (snow heat : Kind)
    (condition : Nat → Kind)
    (strictEternity endless : Prop)
    (transition : condition 0 = snow ∧ condition 1 = heat)
    (difference : snow ≠ heat)
    (strict : strictEternity → condition 0 = condition 1)
    (noEnd : endless)
    : endless ∧ ¬ strictEternity := ⟨noEnd,fun h => difference (transition.1.symm.trans ((strict h).trans transition.2))⟩

/-- ST I. 10.3, ad 3 Necessary truth in an intellect. -/
theorem eternal_truth_in_an_intellect_does_not_produce_a_second_eternal_knower
    (Person Kind : Type)
    (god : Person)
    (proposition : Kind)
    (eternalIntellect : Person → Prop)
    (knows : Person → Kind → Prop)
    (unique : ∀ p, eternalIntellect p → p = god)
    (truth : ∃ p, eternalIntellect p ∧ knows p proposition)
    : knows god proposition ∧ ¬ (∃ p, p ≠ god ∧ eternalIntellect p) := by obtain ⟨p,h,k⟩ := truth; exact ⟨unique p h ▸ k,fun ⟨x,d,e⟩ => d (unique _ e)⟩

/-- ST I. 10.4, arg. 1 An hour within a day. -/
theorem the_hours_analogy_yields_part_of_eternity_only_under_a_common_genus_of_measures
    (Kind : Type)
    (time eternity : Kind)
    (part : Kind → Kind → Prop)
    (nested : part eternity time ∨ part time eternity)
    (excess : ¬ part eternity time)
    : part time eternity := nested.resolve_left excess

/-- ST I. 10.4, arg. 2 Aristotle on the same now. -/
theorem identity_of_the_subject_of_each_now_would_identify_eternity_and_time_only_with_a_further_equivalence
    (Kind : Type)
    (eternity now time : Kind)
    (unchanged : eternity = now)
    (substantial : now = time)
    : eternity = time := unchanged.trans substantial

/-- ST I. 10.4, arg. 3 The analogy with the first motion. -/
theorem assigning_the_first_beings_measure_to_every_being_makes_corruptibles_the_test_case
    (Kind : Type)
    (body eternity time : Kind)
    (measures : Kind → Kind → Prop)
    (part : Kind → Kind → Prop)
    (universal : ∀ k, measures eternity k)
    (temporal : measures time body)
    (comparison : ∀ p q k, measures p k → measures q k → p = q ∨ part p q)
    : time = eternity ∨ part time eternity := comparison _ _ _ temporal (universal _)

/-- ST I. 10.4, s. c. The contrary from before and after. -/
theorem one_measure_has_successive_phases_and_the_other_excludes_them
    (Kind : Type)
    (time eternity : Kind)
    (successive : Kind → Prop)
    (temporal : successive time)
    (simultaneous : ¬ successive eternity)
    : time ≠ eternity := fun h => simultaneous (h ▸ temporal)

/-- ST I. 10.4, co. The interval and the whole series. -/
theorem a_finite_interval_can_be_measured_inside_a_series_with_no_last_revolution

    : ∀ n : Nat, n < n + 1 ∧ (∃ m : Nat, n + 1 < m) := fun n => ⟨Nat.lt_succ_self _,⟨n+2,by omega⟩⟩

/-- ST I. 10.4, ad 1 The premise hidden in the day and hour comparison. -/
theorem a_nesting_rule_restricted_to_one_kind_of_measure_cannot_be_applied_across_the_two_kinds
    (Kind : Type)
    (time eternity : Kind)
    (kindOf : Kind → Nat)
    (both : Kind → Kind → Prop)
    (together : both time eternity)
    (different : kindOf time ≠ kindOf eternity)
    : ¬ (∀ x y, both x y → kindOf x = kindOf y) := fun all => different (all _ _ together)

/-- ST I. 10.4, ad 2 The moving subject and the now. -/
theorem sameness_of_the_moving_subject_is_compatible_with_change_of_its_position
    (Kind : Type)
    (first later : Nat)
    (subjectAt positionAt : Nat → Kind)
    (subject : subjectAt first = subjectAt later)
    (motion : positionAt first ≠ positionAt later)
    : ¬ (∀ s t, subjectAt s = subjectAt t → positionAt s = positionAt t) := fun all => motion (all _ _ subject)

/-- ST I. 10.4, ad 3 Time also measures rest. -/
theorem temporary_rest_is_a_case_of_temporal_measurement_without_actual_motion
    (Kind : Type)
    (resting : Kind)
    (canMove moves measuredInTime : Kind → Prop)
    (rest : canMove resting ∧ ¬ moves resting)
    (suitability : ∀ k, canMove k → measuredInTime k)
    : ∃ k, measuredInTime k ∧ ¬ moves k := ⟨resting,suitability _ rest.1,rest.2⟩

end Aquinas.Prima
