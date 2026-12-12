import Scholasticism.Aquinas.ParticipationAndSuccessiveDuration

namespace Aquinas.Prima

/-- ST I. 10.5, arg. 1 Augustine on the temporal movement of a spirit. -/
theorem one_spirits_two_measures_coincide_only_if_the_subject_can_be_measured_in_just_one_respect
    (Kind : Type)
    (spirit time aevum : Kind)
    (measures : Kind → Kind → Prop)
    (augustine : measures time spirit)
    (substance : measures aevum spirit)
    (unique : ∀ x y k, measures x k → measures y k → x = y)
    : time = aevum := unique _ _ _ augustine substance

/-- ST I. 10.5, arg. 2 The comparison in Sirach. -/
theorem aeviternity_would_be_time_if_successive_and_strictly_eternal_exhausted_the_alternatives
    (Kind : Type)
    (aevum eternity time : Kind)
    (priority : aevum ≠ eternity)
    (division : aevum = eternity ∨ aevum = time)
    : aevum = time := division.resolve_left priority

/-- ST I. 10.5, arg. 3 The objection from the settled past. -/
theorem identical_modal_status_of_past_and_future_being_would_rule_out_the_possible_cessation_of_a_created_spirit
    (pastSettled futureSettled canCease : Prop)
    (fixedPast : pastSettled)
    (parity : pastSettled → futureSettled)
    (divinePower : canCease)
    (conflict : futureSettled → ¬ canCease)
    : False := conflict (parity fixedPast) divinePower

/-- ST I. 10.5, arg. 4 Does a simultaneous aevum give an infinite creature?. -/
theorem the_objection_identifies_unbounded_future_duration_with_an_actually_infinite_created_subject
    (simultaneous noTemporalEnd infiniteEssence : Prop)
    (duration : noTemporalEnd)
    (transfer : simultaneous → noTemporalEnd → infiniteEssence)
    (creature : ¬ infiniteEssence)
    : ¬ simultaneous := fun h => creature (transfer h duration)

/-- ST I. 10.5, s. c. Boethius on time proceeding from aevum. -/
theorem boethiuss_procession_of_time_from_aevum_separates_the_two_under_asymmetric_priority
    (Kind : Type)
    (time aevum : Kind)
    (proceedsFrom : Kind → Kind → Prop)
    (boethius : proceedsFrom time aevum)
    (asymmetry : ∀ k, ¬ proceedsFrom k k)
    : time ≠ aevum := fun e => asymmetry _ (e ▸ boethius)

/-- ST I. 10.5, co. Which boundary is essential to the distinction?. -/
theorem a_difference_of_beginning_and_end_alone_cannot_characterize_aeviternity
    (Kind : Type)
    (creature : Kind)
    (aeviternal hasEndpoint : Kind → Prop)
    (hypothesis : aeviternal creature ∧ hasEndpoint creature)
    : ¬ (∀ k, aeviternal k → ¬ hasEndpoint k) := fun all => all _ hypothesis.1 hypothesis.2

/-- ST I. 10.5, co. The objection to succession without renewal. -/
theorem intrinsic_before_and_after_in_the_measure_require_novelty_in_its_later_phase
    (earlierLater simultaneous renewal stableMeasured : Prop)
    (exclusive : earlierLater → ¬ simultaneous)
    (arrival : earlierLater → ¬ simultaneous → renewal)
    (dependence : stableMeasured → ¬ earlierLater)
    : (earlierLater → renewal) ∧ (stableMeasured → ¬ earlierLater) := ⟨fun h => arrival h (exclusive h),dependence⟩

/-- ST I. 10.5, co. The proposed intermediate measure. -/
theorem aeviternal_being_and_a_mutable_associated_operation_exclude_both_extreme_descriptions
    (Kind : Type)
    (spirit : Kind)
    (intrinsic associated : Kind → Prop)
    (stable : ¬ intrinsic spirit)
    (changing : associated spirit)
    : ¬ (∀ k, associated k → intrinsic k) ∧ ¬ (∀ k, ¬ intrinsic k → ¬ associated k) := ⟨fun all => stable (all _ changing),fun all => all _ stable changing⟩

/-- ST I. 10.5, ad 1 Three distinct respects of the spiritual creature. -/
theorem one_spirit_can_have_a_temporal_operation_stable_natural_being_and_a_participated_vision
    (Kind : Type)
    (affection being vision : Kind)
    (successive participated : Kind → Prop)
    (operation : successive affection)
    (nature : ¬ successive being)
    (glory : participated vision)
    : affection ≠ being ∧ participated vision := ⟨fun e => nature (e ▸ operation),glory⟩

/-- ST I. 10.5, ad 2 An aevum without intrinsic succession. -/
theorem simultaneous_possession_is_not_sufficient_for_eternity_if_accompanying_change_is_possible
    (Kind : Type)
    (aevum : Kind)
    (simultaneous accompanying eternal : Kind → Prop)
    (middle : simultaneous aevum ∧ accompanying aevum)
    (excludes : ∀ k, eternal k → ¬ accompanying k)
    : ¬ (∀ k, simultaneous k → eternal k) := fun all => excludes _ (all _ middle.1) middle.2

/-- ST I. 10.5, ad 3 An angel’s future and a settled past. -/
theorem two_possible_histories_can_share_an_actual_past_and_diverge_in_the_angels_future
    (Kind : Type)
    (continued ended : Kind)
    (past future : Kind → Prop)
    (pastFact : past continued ∧ past ended)
    (decision : future continued ∧ ¬ future ended)
    : (∃ k, past k ∧ future k) ∧ (∃ k, past k ∧ ¬ future k) ∧ ¬ (∀ k, past k → future k) := ⟨⟨continued,pastFact.1,decision.1⟩,⟨ended,pastFact.2,decision.2⟩,fun all => decision.2 (all _ pastFact.2)⟩

/-- ST I. 10.5, ad 4 An infinite duration in one respect. -/
theorem being_without_a_temporal_bound_is_compatible_with_a_determinate_created_nature
    (Kind : Type)
    (creature : Kind)
    (temporalBound natureBound : Kind → Prop)
    (duration : ¬ temporalBound creature)
    (essence : natureBound creature)
    : ¬ (∀ k, ¬ temporalBound k → ¬ natureBound k) := fun all => all _ duration essence

/-- ST I. 10.6, arg. 1 The apocryphal Esdras text. -/
theorem the_plural_ages_in_esdras_would_imply_many_measures_only_if_the_interpretation_distinguishes_the_standards
    (Kind : Type)
    (first later : Kind)
    (standard : Kind → Nat)
    (ages : first ≠ later)
    (reading : ∀ x y, standard x = standard y → x = y)
    : standard first ≠ standard later := fun h => ages (reading _ _ h)

/-- ST I. 10.6, arg. 2 Stars and angels. -/
theorem different_kinds_of_substance_would_require_different_measures_if_measure_tracks_natural_genus
    (Kind : Type)
    (star angel : Kind)
    (genus measure : Kind → Nat)
    (distinct : genus star ≠ genus angel)
    (separates : ∀ x y, measure x = measure y → genus x = genus y)
    : measure star ≠ measure angel := fun h => distinct (separates _ _ h)

/-- ST I. 10.6, arg. 3 Different beginnings of human souls. -/
theorem an_earlier_and_a_later_beginning_imply_two_measures_only_if_sameness_of_measure_fixes_the_start
    (Person : Type)
    (early late : Person)
    (begins standard : Person → Nat)
    (staggered : begins early < begins late)
    (comparison : ∀ x y, standard x = standard y → begins x = begins y)
    : standard early ≠ standard late := fun h => (Nat.ne_of_lt staggered) (comparison _ _ h)

/-- ST I. 10.6, arg. 4 The objector’s causal condition. -/
theorem requiring_causal_dependence_for_every_common_standard_excludes_a_standard_shared_by_independent_angels
    (Kind : Type)
    (one two : Kind)
    (causes : Kind → Kind → Prop)
    (standard : Kind → Nat)
    (independent : ¬ causes one two ∧ ¬ causes two one)
    (causal : ∀ x y, standard x = standard y → causes x y ∨ causes y x)
    : standard one ≠ standard two := fun h => (causal _ _ h).elim independent.1 independent.2

/-- ST I. 10.6, s. c. A fortiori from one time. -/
theorem the_contrary_infers_unity_of_aevum_via_an_ordering_by_simplicity
    (aevumCount timeCount : Nat)
    (timeOne : timeCount = 1)
    (existsMeasure : 0 < aevumCount)
    (simplicity : aevumCount ≤ timeCount)
    : aevumCount = 1 := by omega

/-- ST I. 10.6, co. Ten cubits of cloth. -/
theorem one_abstract_count_does_not_identify_two_concrete_quantities_in_which_it_is_found
    (Kind : Type)
    (first second : Kind)
    (cubits : Kind → Nat)
    (different : first ≠ second)
    (ten : cubits first = 10 ∧ cubits second = 10)
    : cubits first = cubits second ∧ ¬ (∀ x y, cubits x = cubits y → x = y) := by have eq := ten.1.trans ten.2.symm; exact ⟨eq,fun all => different (all _ _ eq)⟩

/-- ST I. 10.6, co. Two further explanations of one time. -/
theorem common_origin_or_common_remote_matter_gives_only_relative_unity
    (Kind : Type)
    (first second : Kind)
    (source matter measure : Kind → Nat)
    (oneOrigin : source first = source second)
    (oneMatter : matter first = matter second)
    (plurality : measure first ≠ measure second)
    : ¬ (∀ x y, source x = source y → matter x = matter y → measure x = measure y) := fun all => plurality (all _ _ oneOrigin oneMatter)

/-- ST I. 10.6, co. Origen, Dionysius and the first standard. -/
theorem the_choice_between_one_aevum_and_several_depends_on_the_order_of_first_measured_beings
    (Kind : Type)
    (first : Kind)
    (aeviternal : Kind → Prop)
    (standard : Kind → Kind)
    (primary : Kind → Prop)
    (assignment : ∀ k, aeviternal k → primary (standard k))
    (hierarchy : ∀ k, primary k → k = first)
    : ∀ x y, aeviternal x → aeviternal y → standard x = standard y := fun x y hx hy => (hierarchy _ (assignment x hx)).trans (hierarchy _ (assignment y hy)).symm

/-- ST I. 10.6, ad 1 An age as a period. -/
theorem distinct_periods_of_particular_things_do_not_require_distinct_standards
    (Kind : Type)
    (first later : Kind)
    (period standard : Kind → Nat)
    (distinct : period first ≠ period later)
    (common : standard first = standard later)
    : ¬ (∀ x y, standard x = standard y → period x = period y) := fun all => distinct (all _ _ common)

/-- ST I. 10.6, ad 2 The common principle relevant to measure. -/
theorem differing_natural_genera_can_share_the_mode_of_being_relevant_to_a_measure
    (Kind : Type)
    (star angel : Kind)
    (genus standard : Kind → Nat)
    (stableBeing : Kind → Prop)
    (difference : genus star ≠ genus angel)
    (agreement : stableBeing star ∧ stableBeing angel)
    (rule : ∀ x y, stableBeing x → stableBeing y → standard x = standard y)
    : genus star ≠ genus angel ∧ standard star = standard angel := ⟨difference,rule _ _ agreement.1 agreement.2⟩

/-- ST I. 10.6, ad 3 Different starts under the same clock. -/
theorem a_common_first_measure_does_not_make_beginning_times_equal
    (Kind : Type)
    (first later : Kind)
    (starts standard : Kind → Nat)
    (different : starts first ≠ starts later)
    (common : standard first = standard later)
    : ¬ (∀ x y, standard x = standard y → starts x = starts y) := fun all => different (all _ _ common)

/-- ST I. 10.6, ad 4 Simplicity and causation. -/
theorem measurement_by_a_simpler_standard_does_not_require_it_to_cause_each_measured_thing
    (Kind : Type)
    (first second : Kind)
    (measures causes : Kind → Kind → Prop)
    (standard : measures first second)
    (origin : ¬ causes first second)
    : ¬ (∀ x y, measures x y → causes x y) := fun all => origin (all _ _ standard)

end Aquinas.Prima
